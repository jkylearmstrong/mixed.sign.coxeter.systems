"""Steps 4 and 5: the link table and the dependency graph of one paper.

    python papers/pipeline/build.py papers/valdivia-1006.4409 --refresh-lean   # after `lake build`
    python papers/pipeline/build.py papers/valdivia-1006.4409 --check

Reads ``paper.yml``, ``links.yml``, ``items.json`` (numbers, types, pages and printed citations;
no text) and ``lean_graph.json`` (exported from the compiled Lean library). Writes

* ``STATEMENTS.md``, the table that links each statement to its Lean and Python;
* ``graph.json``, the dependency graph. Its edges are of three types, kept apart:
  ``cites`` (the paper's text uses one statement for another), ``lean`` (a Lean declaration uses
  another, read from the compiled library) and ``formalizes`` (a statement and its Lean; this link
  is a reading, not a proof).
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
EXPORTER = ROOT / "scripts" / "analysis" / "DeclGraph.lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# The repository's own Lean, which the papers' libraries import, and the name of its nodes.
LIBRARY = {"MixedSignCoxeter": "dissertation", "MathlibDraft": "repository"}
STATUS = {
    "proved": "proved",
    "model": "proved for the matrix model",
    "input": "defined in the matrix model (an input, not checked by Lean)",
    "conditional": "deduction proved from named assumptions",
    "stated": "stated, not proved",
    "definitions": "needs definitions Mathlib lacks",
    "open": "reading not settled, so not stated yet",
    "prose": "question or remark",
}


def dump(graph: dict) -> str:
    """JSON with one node or edge per line, so that a change gives a small diff."""
    rows = lambda xs: ",\n".join("  " + json.dumps(x, ensure_ascii=False) for x in xs)  # noqa: E731
    head = "".join(f' {json.dumps(k)}: {json.dumps(v)},\n' for k, v in graph.items() if k not in ("nodes", "edges"))
    return f'{{\n{head} "nodes": [\n{rows(graph["nodes"])}\n ],\n "edges": [\n{rows(graph["edges"])}\n ]\n}}\n'


def load(paper: Path):
    config = yaml.safe_load((paper / "paper.yml").read_text(encoding="utf-8"))
    links = yaml.safe_load((paper / "links.yml").read_text(encoding="utf-8"))
    raw = paper / "private" / "items_raw.json"
    items = paper / "items.json"
    if raw.exists():  # refresh the text-free copy
        keep = [{k: i[k] for k in ("number", "type", "page", "section", "cites")} for i in json.loads(raw.read_text("utf-8"))]
        items.write_text(json.dumps(keep, indent=1) + "\n", encoding="utf-8")
    return config, links, json.loads(items.read_text(encoding="utf-8"))


def export_lean(paper: Path, config: dict) -> None:
    """Run the dissertation's exporter on this paper's library and the project code it imports."""
    source = EXPORTER.read_text(encoding="utf-8").replace("import MixedSignCoxeter\n", f"import {config['lean_library']}\n")
    roots = " || ".join(f"(`{r}).isPrefixOf m" for r in [*config["lean_roots"], *LIBRARY])
    source = source.replace("projectRoot.isPrefixOf m", roots)
    with tempfile.TemporaryDirectory() as tmp:
        script, out = Path(tmp) / "Export.lean", Path(tmp) / "graph.json"
        script.write_text(source, encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(script)], cwd=paper / "lean", check=True,
                       env={**os.environ, "DECLGRAPH_OUT": str(out)})
        graph = json.loads(out.read_text(encoding="utf-8"))
    decls = {d["name"]: d for d in graph["declarations"]}
    own = {n for n, d in decls.items() if d["module"].split(".")[0] in config["lean_roots"]}
    keep, todo = set(), list(own)
    while todo:  # own declarations and everything of the dissertation's library they rest on
        name = todo.pop()
        if name not in keep:
            keep.add(name)
            todo += [u for u in decls[name]["uses"] if u in decls]
    fields = ("name", "kind", "module", "axioms", "uses")
    data = {"lean_version": graph["lean_version"],
            "declarations": [{f: decls[n][f] for f in fields} for n in sorted(keep)]}
    (paper / "lean_graph.json").write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


def check_links(paper: Path, config: dict, links: dict, items: list[dict], lean: dict) -> list[str]:
    problems = []
    if [i["number"] for i in items] != list(links):
        problems.append("links.yml and items.json do not have the same numbered statements")
    decls = {d["name"]: d for d in lean["declarations"]}
    tests = {n.name for f in (paper / "checks").glob("test_*.py") for n in ast.walk(ast.parse(f.read_text("utf-8")))
             if isinstance(n, ast.FunctionDef)}
    for number, link in links.items():
        if link["status"] not in STATUS:
            problems.append(f"{number}: unknown status {link['status']!r}")
        problems += [f"{number}: no Lean declaration {n}" for n in link.get("lean", []) if n not in decls]
        problems += [f"{number}: no Python test {t}" for t in link.get("python", []) if t not in tests]
        if link["status"] in ("proved", "model", "input", "conditional", "stated") and not link.get("lean"):
            problems.append(f"{number}: status {link['status']} without Lean")
        if link["status"] == "definitions" and not link.get("missing"):
            problems.append(f"{number}: name the missing definitions")
    for d in decls.values():
        extra = set(d["axioms"]) - STANDARD_AXIOMS
        if extra:
            problems.append(f"{d['name']}: uses axioms {sorted(extra)}")
    return problems


def table(config: dict, links: dict, items: list[dict]) -> str:
    out = [f"# {config['title']}", "",
           f"{config['author']}, [arXiv:{config['arxiv']}](https://arxiv.org/abs/{config['arxiv']}). "
           "Generated by `papers/pipeline/build.py` from `links.yml`; do not edit.", "",
           "The descriptions are paraphrases. The Lean statements are an AI's reading of the paper, and the "
           "author has not reviewed them.", ""]
    counts = {s: sum(link["status"] == s for link in links.values()) for s in STATUS}
    out += ["| Status | Statements |", "|---|---|"]
    out += [f"| {STATUS[s]} | {n} |" for s, n in counts.items() if n]
    out += ["", "| Statement | Page | About | Status | Lean | Python |", "|---|---|---|---|---|---|"]
    short = lambda n: f"`{n.split('.', 1)[1] if n.startswith(config['lean_library']) else n}`"  # noqa: E731
    for item in items:
        link = links[item["number"]]
        cell = lambda xs: "<br>".join(xs) or "-"  # noqa: E731
        out.append(f"| {item['type']} {item['number']} | {item['page']} | {link['about'].replace('|', chr(92) + '|')} "
                   f"| {STATUS[link['status']]} | {cell([short(n) for n in link.get('lean', [])])} "
                   f"| {cell([f'`{t}`' for t in link.get('python', [])])} |")
    out += ["", "## What was decided in translation", ""]
    for item in items:
        link = links[item["number"]]
        rows = [("Assumes", "; ".join(link.get("assumes", []))), ("Missing in Mathlib", "; ".join(link.get("missing", [])))]
        rows += [("Decision", d) for d in link.get("decisions", [])]
        rows += [("Remark", link.get("remark", "").strip())]
        rows = [f"- **{k}:** {v}" for k, v in rows if v]
        if rows:
            out += [f"### {item['type']} {item['number']}", "", *rows, ""]
    return "\n".join(out).rstrip() + "\n"


def build_graph(config: dict, links: dict, items: list[dict], lean: dict) -> dict:
    pid = config["id"]
    label = {i["number"]: f"{pid}:{i['number']}" for i in items}
    nodes = [{"id": label[i["number"]], "layer": "statement", "paper": pid, "type": i["type"],
              "about": links[i["number"]]["about"], "status": links[i["number"]]["status"]} for i in items]
    edges = [{"from": label[i["number"]], "to": label[c], "type": "cites", "printed": c in i["cites"]}
             for i in items for c in sorted({*i["cites"], *links[i["number"]].get("cites", [])})]
    for d in lean["declarations"]:
        library = LIBRARY.get(d["module"].split(".")[0], pid)
        nodes.append({"id": f"lean:{d['name']}", "layer": "lean", "paper": library, "type": d["kind"]})
        edges += [{"from": f"lean:{d['name']}", "to": f"lean:{u}", "type": "lean"} for u in d["uses"]]
    edges += [{"from": label[n], "to": f"lean:{x}", "type": "formalizes"}
              for n, link in links.items() for x in link.get("lean", [])]
    return {"paper": pid, "arxiv": config["arxiv"], "nodes": nodes, "edges": edges}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("paper", type=Path)
    parser.add_argument("--refresh-lean", action="store_true", help="export the Lean graph first")
    parser.add_argument("--check", action="store_true", help="exit 1 if a committed output is stale")
    args = parser.parse_args()
    config, links, items = load(args.paper)
    if args.refresh_lean:
        export_lean(args.paper, config)
    lean = json.loads((args.paper / "lean_graph.json").read_text(encoding="utf-8"))
    problems = check_links(args.paper, config, links, items, lean)
    outputs = {}
    if not problems:
        outputs = {"STATEMENTS.md": table(config, links, items),
                   "graph.json": dump(build_graph(config, links, items, lean))}
    for name, text in outputs.items():
        path = args.paper / name
        if args.check:
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                problems.append(f"{path} is stale")
        else:
            path.write_text(text, encoding="utf-8")
    for p in problems:
        print("PROBLEM:", p, file=sys.stderr)
    if not problems:
        shared = sorted(d["name"] for d in lean["declarations"] if d["module"].split(".")[0] in LIBRARY)
        kinds = {d["name"]: d["kind"] for d in lean["declarations"]}
        print(f"{len(items)} statements linked; {len(lean['declarations']) - len(shared)} own Lean declarations")
        print("used from the repository's own library:", ", ".join(f"{n} ({kinds[n]})" for n in shared) or "nothing")
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
