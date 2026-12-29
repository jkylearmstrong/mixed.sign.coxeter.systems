"""Step 7: the index by author. Who wrote the mathematics behind each statement and function?

    python papers/pipeline/index.py                     # write authors.json and AUTHORS.md
    python papers/pipeline/index.py --check             # exit 1 if they are stale or a source is missing
    python papers/pipeline/index.py --find lemma_2_7    # who wrote it, and where

The index covers the numbered statements of the three papers, every Lean declaration in the
repository's libraries, and every Python function of the package and of the papers' checks.
Tests, scripts and the restated files (``Headline``, ``Challenge``, ``Solution``) are left out.

``link`` says how an entry got its sources:

* ``statement``: the entry is the numbered statement itself;
* ``named``: a link table, the theorem registry, the declaration's name or its docstring names the statement;
* ``module``: a helper, with the source that ``papers/sources.yml`` gives for its module.

``supports`` lists the statements whose Lean uses a declaration, read from the compiled libraries.
"""

from __future__ import annotations

import argparse
import ast
import csv
import json
import re
import sys
from pathlib import Path

import yaml
from build import ROOT

PAPERS = ROOT / "papers"
LINKED = {"valdivia": "valdivia-1006.4409", "hironaka": "hironaka-1110.1013"}
LEAN_FOLDERS = ["lean/MixedSignCoxeter", "lean/MathlibDraft", "lean/Bridges", "papers/valdivia-1006.4409/lean/ValdiviaPenner",
                "papers/hironaka-1110.1013/lean/HironakaCoxeter", "papers/joined/lean/JoinedPapers.lean"]
PYTHON_FOLDERS = ["src/mixed_sign_coxeter", "papers/valdivia-1006.4409/checks", "papers/hironaka-1110.1013/checks",
                  "papers/joined/checks"]
KEYWORDS = "theorem|lemma|def|abbrev|structure|inductive|class|instance"
DECL = re.compile(rf"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|unsafe|partial)\s+)*({KEYWORDS})\s+([^\s:({{\[]+)")
SCOPE = re.compile(r"^(?:noncomputable\s+)?(namespace|section|end)\b\s*(\S*)")
KIND = r"(?:Theorem|Lemma|Proposition|Prop\.|Corollary|Cor\.|Remark|Rem\.|Definition|Defs?\.|Example|Question|Qs)"
CITED = re.compile(KIND + r"s?\s+(\d\.\d+(?:(?:,| and| /)\s+\d\.\d+)*)")
IN_NAME = re.compile(r"(?:^|[._])(?:theorem|lemma|prop|proposition|corollary|cor|definition|remark|example|question)_(\d)_(\d+)(?![\d])")


def read_yaml(path: Path):
    return yaml.safe_load(path.read_text(encoding="utf-8"))


def lean_declarations(path: Path) -> list[tuple[str, str]]:
    """(kind, full name) of each named declaration in a file, by following its namespaces."""
    found, stack, comment = [], [], 0
    for line in path.read_text(encoding="utf-8").splitlines():
        inside = comment > 0
        comment += line.count("/-") - line.count("-/")
        if inside or line.startswith(("--", "/-")) and "-/" not in line:
            continue
        line = re.sub(r"^/-.*?-/\s*", "", line)
        if m := SCOPE.match(line):
            word, name = m.groups()
            if word != "end":
                stack.append((word, name))
            elif stack:
                stack.pop()
        elif (m := DECL.match(line)) and m.group(2) not in ("where", ":"):
            name = m.group(2)
            spaces = [n for w, n in stack if w == "namespace"]
            found.append((m.group(1), name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join([*spaces, name])))
    return found


def python_functions(path: Path) -> list[tuple[str, str, str]]:
    """(kind, qualified name, docstring) of the functions, classes and methods of a file."""
    module = f"mixed_sign_coxeter.{path.stem}" if path.parent.name == "mixed_sign_coxeter" else path.stem
    found = []
    for node in ast.parse(path.read_text(encoding="utf-8")).body:
        inner = [(f"{node.name}.", x) for x in node.body] if isinstance(node, ast.ClassDef) else []
        for prefix, x in [("", node), *inner]:
            if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                kind = "class" if isinstance(x, ast.ClassDef) else "function"
                found.append((kind, f"{module}.{prefix}{x.name}", ast.get_docstring(x) or ""))
    return found


def cited(text: str) -> list[str]:
    return [n for group in CITED.findall(text) for n in re.findall(r"\d\.\d+", group)]


class Index:
    def __init__(self) -> None:
        self.data = read_yaml(PAPERS / "sources.yml")
        self.problems: list[str] = []
        self.links = {p: read_yaml(PAPERS / folder / "links.yml") for p, folder in LINKED.items()}
        self.joins = read_yaml(PAPERS / "joined" / "joins.yml")
        with open(ROOT / "original" / "mixed_sign_coxeter_statements_lean.csv", encoding="utf-8", newline="") as f:
            self.rows = {r["number"]: r for r in csv.DictReader(f)}
        self.statements = {f"dissertation:{n}": (r["type"], int(r["page"].split("-")[0])) for n, r in self.rows.items()}
        for p, folder in LINKED.items():
            items = json.loads((PAPERS / folder / "items.json").read_text(encoding="utf-8"))
            self.statements |= {f"{p}:{i['number']}": (i["type"], i["page"]) for i in items}
        self.files: dict[str, set[str]] = {}  # where the dissertation's table says a symbol is
        self.supports = self._supports()

    def source(self, text: str, owner: str) -> dict:
        """``work``, ``work:number`` or ``work: place`` as a record; anything unknown is a problem."""
        work, _, rest = text.partition(":")
        if work not in self.data["works"]:
            self.problems.append(f"{owner}: unknown work {work!r}")
        if not rest:
            return {"work": work}
        if rest.startswith(" "):
            return {"work": work, "place": rest.strip()}
        if text not in self.statements:
            self.problems.append(f"{owner}: no statement {text}")
            return {"work": work}
        kind, page = self.statements[text]
        return {"work": work, "statement": f"{kind} {rest}", "page": page}

    def _supports(self) -> dict[str, list[str]]:
        """For each Lean declaration, the statements whose Lean uses it, directly or not."""
        graph = json.loads((PAPERS / "joined" / "graph.json").read_text(encoding="utf-8"))
        users: dict[str, list[str]] = {}
        for e in graph["edges"]:
            if e["type"] in ("lean", "formalizes"):
                users.setdefault(e["to"], []).append(e["from"])
        out = {}
        for start in users:
            seen, todo = {start}, [start]
            while todo:
                for u in users.get(todo.pop(), []):
                    if u not in seen:
                        seen.add(u)
                        todo.append(u)
            out[start.removeprefix("lean:")] = [s for s in self.statements if s in seen]
        return out

    def named(self) -> tuple[dict[str, set[str]], dict[str, set[str]]]:
        """Names that the tables link to a statement: Lean and Python, by full or by last name."""
        lean: dict[str, set[str]] = {}
        python: dict[str, set[str]] = {}
        split = lambda s, sep: [x.strip() for x in s.split(sep) if x.strip()]  # noqa: E731
        for n, r in self.rows.items():
            for symbols, files in ((r["lean_symbol"], r["lean_file"]), (r["mathlib_draft_symbol"], r["mathlib_draft_file"])):
                for symbol in split(symbols, ";"):
                    lean.setdefault(symbol, set()).add(f"dissertation:{n}")
                    self.files.setdefault(symbol, set()).update(split(files, ";"))
        fidelity = read_yaml(ROOT / "data" / "fidelity.yml")
        for d in fidelity["definitions"]:
            for symbol in filter(None, (d["lean"], d.get("agrees"))):
                lean.setdefault(symbol, set()).add(f"dissertation:{d['number']}")
        for n, s in fidelity["statements"].items():
            if s.get("python"):
                python.setdefault(s["python"], set()).add(f"dissertation:{n}")
        for a in fidelity["appendices"]:
            place = "dissertation: " + re.split(r"\. |, ", a["claim"])[0]
            for table, key in ((lean, "lean"), (python, "python")):
                if a.get(key):
                    table.setdefault(a[key], set()).add(place)
        for t in read_yaml(ROOT / "data" / "theorems.yml")["theorems"]:
            refs, numbers = split(t["python_ref"], " / "), re.findall(r"\b\d\.\d+", t["dissertation_ref"])
            if len(refs) > 1 and len(numbers) > 1:
                continue  # it does not say which function goes with which statement
            for ref in refs if numbers else []:
                name = ref.split("(")[0].removeprefix("principal_search.")
                python.setdefault(name, set()).update(f"dissertation:{n}" for n in numbers)
        for p, links in self.links.items():
            for n, link in links.items():
                for table, key in ((lean, "lean"), (python, "python")):
                    for symbol in link.get(key, []):
                        table.setdefault(symbol, set()).add(f"{p}:{n}")
        for j in self.joins["joins"]:
            if j.get("lean"):
                lean.setdefault(j["lean"], set()).update([*j["sources"], "project"])
        for t in self.joins["together"]:
            for symbol in t.get("lean", []):
                lean.setdefault(symbol, set()).update([*t["sources"], "project"])
        return lean, python

    def entry(self, name: str, kind: str, file: str, links: set[str], fallback: list[str] | None) -> dict:
        if fallback is None:
            self.problems.append(f"{name} ({file}): its module has no entry in papers/sources.yml")
            fallback = []
        # A work that a module credits stays credited when a declaration also has a statement.
        credits = [s for s in fallback if s in self.data["works"] and s not in ("project", *LINKED, "dissertation", "standard")]
        order = {s: i for i, s in enumerate(self.statements)}
        chosen = sorted(links, key=lambda s: (s == "project", order.get(s, -1), s)) + credits if links else fallback
        if not chosen:
            self.problems.append(f"{name} ({file}): no source")
        return {"name": name, "kind": kind, "file": file, "link": "named" if links else "module",
                "sources": [self.source(s, name) for s in chosen]}

    def build(self) -> list[dict]:
        lean_links, python_links = self.named()
        used = set()
        entries = []
        for s, (kind, _) in self.statements.items():
            work, number = s.split(":")
            credits = self.data["credited"].get(s, []) if work == "dissertation" else self.links[work][number].get("credited", [])
            e = {"name": s, "kind": kind, "link": "statement", "sources": [self.source(s, s)]}
            entries.append(e | ({"credits": [self.source(c, s) for c in credits]} if credits else {}))
        modules = set()
        for folder in LEAN_FOLDERS:
            path = ROOT / folder
            # By `parts`, because Windows orders paths without regard to case.
            for file in sorted(path.rglob("*.lean"), key=lambda f: f.parts) if path.is_dir() else [path]:
                module = file.stem if not path.is_dir() else f"{path.name}.{file.stem}"
                modules.add(module)
                for kind, name in lean_declarations(file):
                    # A table gives a full name, or a last part of it that is enough inside one library.
                    parts = name.split(".")
                    keys = [k for i in range(len(parts)) if (k := ".".join(parts[i:])) in lean_links]
                    if not folder.startswith("lean/"):
                        keys = [k for k in keys if k == name]
                    place = file.relative_to(ROOT).as_posix()
                    keys = [k for k in keys if k == name or k not in self.files or place in self.files[k]]
                    links = {s for k in keys for s in lean_links[k]}
                    used.update(keys)
                    if module.startswith(("MixedSignCoxeter", "MathlibDraft")):
                        links |= {s for a, b in IN_NAME.findall(name) if (s := f"dissertation:{a}.{b}") in self.statements}
                    e = self.entry(name, kind, place, links, self.data["lean"].get(module))
                    if self.supports.get(name):
                        e["supports"] = self.supports[name]
                    entries.append(e)
        for folder in PYTHON_FOLDERS:
            for file in sorted((ROOT / folder).glob("*.py"), key=lambda f: f.parts):
                for kind, name, doc in python_functions(file):
                    module, _, short = name.partition(f"{file.stem}.")
                    module += file.stem
                    modules.add(module)
                    keys = {k for k in (short, short.split(".")[-1]) if k in python_links}
                    used.update(keys)
                    links = {s for k in keys for s in python_links[k]}
                    if folder.startswith("src/"):
                        links |= {f"dissertation:{n}" for n in cited(doc) if n in self.rows}
                    entries.append(self.entry(name, kind, file.relative_to(ROOT).as_posix(), links, self.data["python"].get(module)))
        for table in ("lean", "python"):
            self.problems += [f"papers/sources.yml: no module {m}" for m in self.data[table] if m not in modules]
        self.problems += [f"no declaration found for the linked name {k}" for k in sorted({*lean_links, *python_links} - used)]
        return entries

    def describe(self, source: dict, full: bool = False) -> str:
        work = self.data["works"][source["work"]]
        where = ", ".join(filter(None, (source.get("statement") or source.get("place"),
                                        f"p. {source['page']}" if "page" in source else "")))
        text = f"{work['author']}, *{work['title']}*, {work['where']}" if full else work["author"]
        return f"{text}: {where}" if where else text

    def page(self, entries: list[dict]) -> str:
        works = self.data["works"]
        out = ["# Who wrote what", "", "Generated by `papers/pipeline/index.py`; do not edit.", "",
               "The author named here wrote the mathematics. The Lean and the Python were written in this project with AI, "
               "and the authors have not reviewed them. `papers/authors.json` has every entry. To look one up:", "",
               "    python papers/pipeline/index.py --find lemma_2_7", "",
               "| Author | Work | Statements | Lean | Python |", "|---|---|---|---|---|"]
        kind = lambda e: "statement" if e["link"] == "statement" else e["file"].rsplit(".", 1)[1]  # noqa: E731
        for key, w in works.items():
            mine = [e for e in entries if key in {s["work"] for s in e["sources"] + e.get("credits", [])}]
            counts = [sum(kind(e) == k for e in mine) for k in ("statement", "lean", "py")]
            if any(counts):
                out.append(f"| {w['author']} | {w['title']}, {w['where']} | " + " | ".join(str(c or "-") for c in counts) + " |")
        out += ["", "An entry with several sources is counted for each of them."]
        by: dict[str, dict[str, list[str]]] = {}
        for e in entries:
            if e["link"] == "named":
                for s in e["sources"]:
                    if "statement" in s:
                        key = f"{s['work']}:{s['statement'].split()[-1]}"
                        by.setdefault(key, {}).setdefault(kind(e), []).append(e["name"].split(".")[-1])

        def cell(names: list[str]) -> str:
            names = list(dict.fromkeys(names))
            return "<br>".join(f"`{n}`" for n in names[:4]) + (f"<br>and {len(names) - 4} more" if len(names) > 4 else "") or "-"
        for key in ("dissertation", *LINKED):
            out += ["", f"## {works[key]['author']}", "", f"*{works[key]['title']}*, {works[key]['where']}", "",
                    "| Statement | Page | Credits | Lean | Python |", "|---|---|---|---|---|"]
            for e in entries:
                if e["link"] == "statement" and e["sources"][0]["work"] == key:
                    s = e["sources"][0]
                    links = by.get(e["name"], {})
                    credits = "; ".join(f"{works[c['work']]['author']}, {works[c['work']]['where']}" for c in e.get("credits", []))
                    out.append(f"| {s['statement']} | {s['page']} | {credits or '-'} | {cell(links.get('lean', []))} | {cell(links.get('py', []))} |")
        out += ["", "## This project", "", "Files whose content is in none of the three papers, or goes beyond them:", ""]
        for table in ("lean", "python"):
            out += [f"- `{m}`: {'; '.join(self.describe(self.source(s, m)) for s in v)}"
                    for m, v in self.data[table].items() if "project" in v]
        return "\n".join(out) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--find", metavar="NAME", help="print the sources of every entry whose name contains NAME")
    args = parser.parse_args()
    index = Index()
    entries = index.build()
    if args.find:
        hits = [e for e in entries if args.find.lower() in e["name"].lower()]
        for e in hits:
            print(e["name"], f"({e['kind']}{', ' + e['file'] if 'file' in e else ''})")
            how = "helper, from its module" if e["link"] == "module" else e["link"]
            for s in e["sources"]:
                print(f"    {index.describe(s, full=True)}  [{how}]")
            for s in e.get("credits", []):
                print(f"    credits {index.describe(s, full=True)}")
            if e.get("supports"):
                print("    used for", ", ".join(e["supports"]))
        return 0 if hits else 1
    rows = ",\n".join(json.dumps(e, ensure_ascii=False) for e in entries)
    outputs = {"authors.json": f"[\n{rows}\n]\n", "AUTHORS.md": index.page(entries)}
    for name, text in outputs.items():
        path = PAPERS / name
        if not args.check:
            path.write_text(text, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != text:
            index.problems.append(f"papers/{name} is stale: run python papers/pipeline/index.py")
    for p in dict.fromkeys(index.problems):
        print("PROBLEM:", p, file=sys.stderr)
    if not index.problems:
        print(f"{len(entries)} entries, each with a source")
    return 1 if index.problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
