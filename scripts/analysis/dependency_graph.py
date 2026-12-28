"""One dependency graph for the whole repository: dissertation, Lean 4, Python.

The repository has three layers that refer to each other only by name:

* **Dissertation statements** -- the 107 numbered items in
  ``original/mixed_sign_coxeter_statements_lean.csv``; each names the Lean
  declarations that formalize it (``lean_symbol``).
* **Lean 4 declarations** -- ``lean/MixedSignCoxeter/``.  Their dependency
  edges come from the compiled ``.olean`` environment (exactly what the kernel
  accepted), exported by ``scripts/analysis/DeclGraph.lean`` into
  ``data/lean_decl_graph.json``.
* **Python functions, classes and methods** -- ``src/mixed_sign_coxeter/``.
  Call edges come from a static ``ast`` pass that resolves ``self.f()``,
  ``cls.f()``, ``Class.f()``, inherited methods and package-relative imports.

Python never calls Lean (and vice versa): the two are checked independently
(``lake build`` / ``pytest``) and tied together by the traceability registry
``data/theorems.yml``, whose entries name a Lean symbol *and* a Python
reference for the same dissertation result.  Those registry entries are the
bridge nodes of the merged graph.

Usage::

    python scripts/analysis/dependency_graph.py                 # rebuild graph from the committed Lean export
    python scripts/analysis/dependency_graph.py --refresh-lean  # re-export Lean first (needs `lake build`)
    python scripts/analysis/dependency_graph.py --check         # exit 1 if committed outputs are stale

Outputs (both committed, both published on the site under ``assets/``):

* ``assets/dependency_graph.json`` -- node-link JSON, loadable with
  ``networkx.node_link_graph(json.load(f), edges="links")``.
* ``assets/dependency_graph.html`` -- self-contained interactive viewer
  (vis-network), with layer filters, search, and links to the source line.

The script also reports Lean declarations that depend on ``sorryAx`` or on an
axiom outside ``propext`` / ``Classical.choice`` / ``Quot.sound`` and fails if
any exist, and lists dissertation statements whose Lean symbols are missing.
"""

from __future__ import annotations

import argparse
import ast
import csv
import json
import os
import shutil
import subprocess
import sys
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
PY_PKG = ROOT / "src" / "mixed_sign_coxeter"
LEAN_DIR = ROOT / "lean"
LEAN_EXPORTER = ROOT / "scripts" / "analysis" / "DeclGraph.lean"
LEAN_JSON = ROOT / "data" / "lean_decl_graph.json"
REGISTRY = ROOT / "data" / "theorems.yml"
STATEMENTS_CSV = ROOT / "original" / "mixed_sign_coxeter_statements_lean.csv"
OUT_JSON = ROOT / "assets" / "dependency_graph.json"
OUT_HTML = ROOT / "assets" / "dependency_graph.html"
REPO_BLOB = "https://github.com/jkylearmstrong/mixed.sign.coxeter.systems/blob/main/"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
# Mathlib declarations worth showing as nodes: the Coxeter API this repo builds on.
EXTERNAL_PREFIXES = ("CoxeterSystem", "CoxeterMatrix")
VIS_NETWORK = "https://unpkg.com/vis-network@9.1.9/standalone/umd/vis-network.min.js"

LAYERS = {
    "statement": {"label": "Dissertation statement", "color": "#b07aa1", "shape": "box"},
    "registry": {"label": "Registry result (Lean ↔ Python bridge)", "color": "#f2a541", "shape": "star"},
    "lean": {"label": "Lean 4 declaration", "color": "#e05d44", "shape": "dot"},
    "mathlib": {"label": "Mathlib Coxeter API", "color": "#8c8c8c", "shape": "diamond"},
    "python": {"label": "Python function / method", "color": "#3776ab", "shape": "triangle"},
}


@dataclass
class Graph:
    nodes: dict[str, dict] = field(default_factory=dict)
    edges: set[tuple[str, str, str]] = field(default_factory=set)

    def add_node(self, node_id: str, **attrs) -> None:
        self.nodes.setdefault(node_id, {}).update(attrs)

    def add_edge(self, src: str, dst: str, kind: str) -> None:
        if src != dst:
            self.edges.add((src, dst, kind))

    def to_node_link(self) -> dict:
        return {
            "directed": True,
            "multigraph": False,
            "graph": {"layers": {k: v["label"] for k, v in LAYERS.items()}},
            "nodes": [{"id": k, **v} for k, v in sorted(self.nodes.items())],
            "links": [{"source": s, "target": t, "kind": k} for s, t, k in sorted(self.edges)],
        }


# --------------------------------------------------------------------------- Python


@dataclass
class _PyDef:
    qualname: str          # mixed_sign_coxeter.module.Class.method
    module: str            # mixed_sign_coxeter.module
    cls: str | None        # enclosing class qualname, if a method
    node: ast.AST
    path: Path


def _module_name(path: Path) -> str:
    rel = path.relative_to(PY_PKG.parent).with_suffix("")
    parts = list(rel.parts)
    if parts[-1] == "__init__":
        parts = parts[:-1]
    return ".".join(parts)


def python_graph(pkg: Path = PY_PKG) -> tuple[dict[str, dict], set[tuple[str, str]]]:
    """Static call graph of the package: ``({qualname: attrs}, {(caller, callee)})``."""
    defs: dict[str, _PyDef] = {}
    classes: dict[str, list[str]] = {}          # class qualname -> base expressions
    imports: dict[str, dict[str, str]] = {}     # module -> local name -> qualname
    module_of: dict[str, str] = {}

    files = sorted(p for p in pkg.rglob("*.py") if "__pycache__" not in p.parts)
    trees = {path: ast.parse(path.read_text(encoding="utf-8"), filename=str(path)) for path in files}
    for path, tree in trees.items():
        mod = _module_name(path)
        imports[mod] = {}
        for stmt in tree.body:
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                q = f"{mod}.{stmt.name}"
                defs[q] = _PyDef(q, mod, None, stmt, path)
            elif isinstance(stmt, ast.ClassDef):
                cq = f"{mod}.{stmt.name}"
                defs[cq] = _PyDef(cq, mod, None, stmt, path)
                classes[cq] = [ast.unparse(b) for b in stmt.bases]
                for sub in stmt.body:
                    if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        q = f"{cq}.{sub.name}"
                        defs[q] = _PyDef(q, mod, cq, sub, path)
            elif isinstance(stmt, ast.ImportFrom) and stmt.level:
                base = mod.split(".")
                if path.name != "__init__.py":
                    base = base[:-1]
                base = base[: len(base) - (stmt.level - 1)] if stmt.level > 1 else base
                target_mod = ".".join(base + ([stmt.module] if stmt.module else []))
                for alias in stmt.names:
                    imports[mod][alias.asname or alias.name] = f"{target_mod}.{alias.name}"
        module_of.update({q: d.module for q, d in defs.items()})

    def resolve_alias(q: str) -> str:
        """Follow re-exports such as ``mixed_sign_coxeter.ReflectionSystem``."""
        seen = set()
        while q not in defs and q not in seen:
            seen.add(q)
            mod, _, name = q.rpartition(".")
            if mod in imports and name in imports[mod]:
                q = imports[mod][name]
            else:
                break
        return q

    def local(mod: str, name: str) -> str | None:
        q = f"{mod}.{name}"
        if q in defs:
            return q
        if name in imports.get(mod, {}):
            q = resolve_alias(imports[mod][name])
            return q if q in defs else None
        return None

    def mro(cq: str) -> list[str]:
        out, todo = [], [cq]
        while todo:
            c = todo.pop(0)
            if c in out or c not in classes:
                continue
            out.append(c)
            for base in classes[c]:
                b = local(defs[c].module, base)
                if b:
                    todo.append(b)
        return out

    def method(cq: str, name: str) -> str | None:
        for c in mro(cq):
            if f"{c}.{name}" in defs:
                return f"{c}.{name}"
        return None

    edges: set[tuple[str, str]] = set()
    for q, d in defs.items():
        if isinstance(d.node, ast.ClassDef):
            for base in classes[q]:
                b = local(d.module, base)
                if b:
                    edges.add((q, b))
            continue
        for sub in ast.walk(d.node):
            target = None
            if isinstance(sub, ast.Call):
                fn = sub.func
            elif isinstance(sub, ast.Attribute) and isinstance(sub.ctx, ast.Load):
                fn = sub  # property access such as ``self.signs``
            else:
                continue
            if isinstance(fn, ast.Name):
                target = local(d.module, fn.id)
                if target and isinstance(defs[target].node, ast.ClassDef):
                    target = method(target, "__init__") or target
            elif isinstance(fn, ast.Attribute):
                owner = fn.value
                if isinstance(owner, ast.Name) and owner.id in ("self", "cls") and d.cls:
                    target = method(d.cls, fn.attr)
                elif isinstance(owner, ast.Name):
                    c = local(d.module, owner.id)
                    if c and c in classes:
                        target = method(c, fn.attr)
                elif isinstance(owner, ast.Call) and isinstance(owner.func, ast.Name) \
                        and owner.func.id == "super" and d.cls:
                    for c in mro(d.cls)[1:]:
                        if f"{c}.{fn.attr}" in defs:
                            target = f"{c}.{fn.attr}"
                            break
            if target and target != q:
                edges.add((q, target))

    nodes = {}
    for q, d in defs.items():
        kind = "class" if isinstance(d.node, ast.ClassDef) else ("method" if d.cls else "function")
        rel = d.path.relative_to(ROOT).as_posix()
        nodes[q] = {
            "kind": kind,
            "module": d.module,
            "file": rel,
            "line": d.node.lineno,
            "url": f"{REPO_BLOB}{rel}#L{d.node.lineno}",
            "has_doc": ast.get_docstring(d.node) is not None,
        }
    return nodes, edges


# --------------------------------------------------------------------------- Lean


def export_lean(out: Path = LEAN_JSON) -> None:
    """Run ``scripts/analysis/DeclGraph.lean`` against the built project."""
    lake = shutil.which("lake")
    if lake is None:
        raise SystemExit("lake not found on PATH; install the toolchain or omit --refresh-lean")
    env = dict(os.environ, DECLGRAPH_OUT=str(out.resolve()))
    subprocess.run([lake, "env", "lean", str(LEAN_EXPORTER.resolve())], cwd=LEAN_DIR, env=env, check=True)
    out.write_text(trim_lean_export(json.loads(out.read_text(encoding="utf-8"))), encoding="utf-8")


def trim_lean_export(data: dict) -> str:
    """Keep only the Mathlib Coxeter API in ``uses_external`` (plus a count of the rest)."""
    for d in data["declarations"]:
        ext = d["uses_external"]
        d["uses_external_count"] = len(ext)
        d["uses_external"] = [n for n in ext if n.split(".")[0] in EXTERNAL_PREFIXES]
    return json.dumps(data, indent=1, sort_keys=True) + "\n"


def load_lean(path: Path = LEAN_JSON) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def lean_short(name: str) -> str:
    for prefix in ("MixedSignCoxeter.",):
        if name.startswith(prefix):
            return name[len(prefix):]
    return name


# --------------------------------------------------------------------------- merge


def _split(value: str, sep: str) -> list[str]:
    return [p.strip() for p in (value or "").split(sep) if p.strip()]


def resolve_lean(symbol: str, by_name: dict[str, dict]) -> str | None:
    """Match a registry/CSV symbol (often unqualified) to an exported declaration."""
    if symbol in by_name:
        return symbol
    hits = [n for n in by_name if n == symbol or n.endswith("." + symbol)]
    if len(hits) == 1:
        return hits[0]
    if hits:  # prefer the shortest qualification
        return sorted(hits, key=len)[0]
    return None


def build_graph(lean: dict, py_nodes: dict[str, dict], py_edges: set[tuple[str, str]]) -> tuple[Graph, dict]:
    g = Graph()
    report: dict[str, list] = {"tainted": [], "missing_lean": [], "missing_python": []}
    decls = {d["name"]: d for d in lean["declarations"] if d.get("line") is not None}

    for name, d in decls.items():
        nonstandard = sorted(set(d["axioms"]) - STANDARD_AXIOMS)
        if nonstandard:
            report["tainted"].append((name, nonstandard))
        rel = "lean/" + d["module"].replace(".", "/") + ".lean"
        g.add_node(
            f"lean:{name}", layer="lean", label=lean_short(name), kind=d["kind"],
            module=d["module"].removeprefix("MixedSignCoxeter."), file=rel, line=d["line"],
            url=f"{REPO_BLOB}{rel}#L{d['line']}", axioms=d["axioms"], has_doc=d["has_doc"],
            tainted=bool(nonstandard),
        )
    for name, d in decls.items():
        for dep in d["uses"]:
            if dep in decls:
                g.add_edge(f"lean:{dep}", f"lean:{name}", "lean-uses")
        for dep in d["uses_external"]:
            if dep.startswith(EXTERNAL_PREFIXES) and "." in dep or dep in EXTERNAL_PREFIXES:
                if dep.split(".")[-1].startswith(("eq_", "inst")) or ".eq_" in dep:
                    continue
                g.add_node(f"mathlib:{dep}", layer="mathlib", label=dep, kind="mathlib",
                           url=f"https://leanprover-community.github.io/mathlib4_docs/find/?pattern={dep}#doc")
                g.add_edge(f"mathlib:{dep}", f"lean:{name}", "mathlib-uses")

    for q, attrs in py_nodes.items():
        g.add_node(f"py:{q}", layer="python", label=q.removeprefix("mixed_sign_coxeter."), **attrs)
    for src, dst in py_edges:
        g.add_edge(f"py:{dst}", f"py:{src}", "python-calls")  # callee -> caller, like Lean deps

    # Dissertation statements -> Lean declarations.
    with STATEMENTS_CSV.open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            sid = f"stmt:{row['number']}"
            g.add_node(sid, layer="statement", label=f"{row['type'][:4]}. {row['number']}",
                       kind=row["type"], status=row["lean_status"], section=row["section"],
                       title=row["statement"][:300], url=row.get("lean_url") or "")
            for sym in _split(row["lean_symbol"], ";"):
                hit = resolve_lean(sym, decls)
                if hit:
                    g.add_edge(f"lean:{hit}", sid, "formalizes")
                else:
                    report["missing_lean"].append((row["number"], sym))

    # Registry results bridge Lean and Python.
    py_by_short: dict[str, list[str]] = defaultdict(list)
    for q in py_nodes:
        parts = q.split(".")
        py_by_short[parts[-1]].append(q)
        if len(parts) >= 2:
            py_by_short[".".join(parts[-2:])].append(q)
    registry = yaml.safe_load(REGISTRY.read_text(encoding="utf-8"))["theorems"]
    for entry in registry:
        rid = f"reg:{entry['id']}"
        g.add_node(rid, layer="registry", label=entry["dissertation_ref"], kind="registry",
                   title=entry["title"], status=entry.get("status", ""), url=entry.get("lean_url", ""))
        for sym in _split(entry.get("lean_symbol", ""), " / "):
            hit = resolve_lean(sym, decls)
            if hit:
                g.add_edge(f"lean:{hit}", rid, "lean-proves")
            else:
                report["missing_lean"].append((entry["id"], sym))
        for ref in _split(entry.get("python_ref", ""), " / "):
            name = ref.split("(")[0].strip()
            hits = py_by_short.get(name) or py_by_short.get(name.split(".")[-1]) or []
            if hits:
                g.add_edge(f"py:{sorted(hits, key=len)[0]}", rid, "python-checks")
            else:
                report["missing_python"].append((entry["id"], ref))
    return g, report


# --------------------------------------------------------------------------- HTML

_HTML = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Repository dependency graph</title>
<script src="__VIS__"></script>
<style>
:root { --bg:#ffffff; --fg:#1f2328; --muted:#59636e; --panel:#f6f8fa; --border:#d1d9e0; }
@media (prefers-color-scheme: dark) { :root:not([data-theme="light"]) {
  --bg:#0d1117; --fg:#e6edf3; --muted:#9198a1; --panel:#161b22; --border:#30363d; } }
:root[data-theme="dark"] { --bg:#0d1117; --fg:#e6edf3; --muted:#9198a1; --panel:#161b22; --border:#30363d; }
html,body { margin:0; height:100%; background:var(--bg); color:var(--fg);
  font:14px/1.45 system-ui,-apple-system,"Segoe UI",sans-serif; }
#bar { display:flex; flex-wrap:wrap; gap:8px 16px; align-items:center; padding:10px 16px;
  border-bottom:1px solid var(--border); background:var(--panel); }
#bar label { display:inline-flex; gap:6px; align-items:center; white-space:nowrap; }
.sw { width:10px; height:10px; border-radius:50%; display:inline-block; }
#q { padding:4px 8px; min-width:200px; border:1px solid var(--border); border-radius:6px;
  background:var(--bg); color:var(--fg); }
#wrap { display:flex; height:calc(100% - 56px); }
#net { flex:1; min-width:0; }
#info { width:320px; max-width:40%; overflow:auto; padding:12px 16px; border-left:1px solid var(--border);
  background:var(--panel); }
#info h3 { margin:.2em 0 .4em; font-size:15px; word-break:break-all; }
#info .m { color:var(--muted); }
#info a { color:#4493f8; }
#info ul { padding-left:18px; margin:.3em 0; }
@media (max-width:700px) { #wrap { flex-direction:column; } #info { width:auto; max-width:none; height:35%;
  border-left:0; border-top:1px solid var(--border); } }
</style>
</head>
<body>
<div id="bar">
  <strong>Layers</strong>
  <span id="layers"></span>
  <input id="q" type="search" placeholder="Search a declaration, e.g. prop_3_10">
  <label><input id="focus" type="checkbox" checked> show only neighbours of selection</label>
  <span class="m" id="stats"></span>
</div>
<div id="wrap"><div id="net"></div><div id="info"><p class="m">__SUMMARY__</p>
<p class="m">Edges point from a dependency to what uses it. Click a node to see what it uses
and what uses it, with a link to its source line.</p></div></div>
<script>
const DATA = __DATA__;
const LAYERS = __LAYERS__;
const enabled = Object.fromEntries(Object.keys(LAYERS).map(k => [k, k !== "mathlib"]));
const byId = new Map(DATA.nodes.map(n => [n.id, n]));
const out = new Map(), inn = new Map();
for (const e of DATA.links) {
  (out.get(e.source) || out.set(e.source, []).get(e.source)).push(e.target);
  (inn.get(e.target) || inn.set(e.target, []).get(e.target)).push(e.source);
}
const nodes = new vis.DataSet(DATA.nodes.map(n => ({
  id: n.id, label: n.label, group: n.layer, shape: LAYERS[n.layer].shape,
  color: n.tainted ? "#ff0000" : LAYERS[n.layer].color, size: n.layer === "statement" ? 14 : 9,
  font: { size: 11 }, title: n.title || n.label,
})));
const edges = new vis.DataSet(DATA.links.map((e, i) => ({ id: i, from: e.source, to: e.target,
  arrows: "to", color: { opacity: 0.35 }, kind: e.kind })));
let selected = null;
const view = new vis.DataView(nodes, { filter: n => {
  const d = byId.get(n.id);
  if (!enabled[d.layer]) return false;
  if (selected && document.getElementById("focus").checked) {
    return n.id === selected || (out.get(selected) || []).includes(n.id) || (inn.get(selected) || []).includes(n.id);
  }
  return true;
}});
const net = new vis.Network(document.getElementById("net"), { nodes: view, edges }, {
  physics: { solver: "forceAtlas2Based", stabilization: { iterations: 250 } },
  interaction: { hover: true, tooltipDelay: 150 }, edges: { smooth: false }, layout: { improvedLayout: false },
});
function esc(s) { return String(s).replace(/[&<>"]/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c])); }
function list(ids) {
  if (!ids || !ids.length) return "<p class='m'>none</p>";
  return "<ul>" + ids.slice().sort().map(i => `<li><a href="#" data-id="${esc(i)}">${esc(byId.get(i).label)}</a>
    <span class="m">${esc(LAYERS[byId.get(i).layer].label)}</span></li>`).join("") + "</ul>";
}
function show(id) {
  selected = id; view.refresh();
  if (document.getElementById("focus").checked) setTimeout(() => net.fit(), 300);
  else net.focus(id, { scale: 1.2, animation: true });
  const n = byId.get(id);
  const info = document.getElementById("info");
  info.innerHTML = `<h3>${esc(n.label)}</h3><p class="m">${esc(LAYERS[n.layer].label)}${n.kind ? " · " + esc(n.kind) : ""}
    ${n.module ? " · " + esc(n.module) : ""}</p>
    ${n.title && n.title !== n.label ? `<p>${esc(n.title)}</p>` : ""}
    ${n.status ? `<p class="m">Status: ${esc(n.status)}</p>` : ""}
    ${n.axioms ? `<p class="m">Axioms: ${n.axioms.length ? esc(n.axioms.join(", ")) : "none"}</p>` : ""}
    ${n.url ? `<p><a href="${esc(n.url)}" target="_blank" rel="noopener">Open source</a></p>` : ""}
    <strong>Uses</strong>${list(inn.get(id))}<strong>Used by</strong>${list(out.get(id))}`;
  info.querySelectorAll("a[data-id]").forEach(a => a.onclick = ev => { ev.preventDefault(); show(a.dataset.id); });
}
net.on("click", p => { if (p.nodes.length) show(p.nodes[0]); else { selected = null; view.refresh(); } });
const lay = document.getElementById("layers");
for (const [k, v] of Object.entries(LAYERS)) {
  const count = DATA.nodes.filter(n => n.layer === k).length;
  const l = document.createElement("label");
  l.innerHTML = `<input type="checkbox" ${enabled[k] ? "checked" : ""}><span class="sw" style="background:${v.color}"></span>${esc(v.label)} (${count})`;
  l.querySelector("input").onchange = e => { enabled[k] = e.target.checked; view.refresh(); };
  lay.appendChild(l);
}
document.getElementById("focus").onchange = () => view.refresh();
document.getElementById("q").addEventListener("change", e => {
  const q = e.target.value.trim().toLowerCase();
  if (!q) return;
  const hit = DATA.nodes.find(n => n.label.toLowerCase() === q) || DATA.nodes.find(n => n.label.toLowerCase().includes(q));
  if (hit) { enabled[hit.layer] = true; lay.querySelectorAll("input")[Object.keys(LAYERS).indexOf(hit.layer)].checked = true; show(hit.id); }
});
document.getElementById("stats").textContent = `${DATA.nodes.length} nodes · ${DATA.links.length} edges`;
</script>
</body>
</html>
"""


def render_html(node_link: dict, summary: str) -> str:
    return (_HTML.replace("__VIS__", VIS_NETWORK)
            .replace("__LAYERS__", json.dumps(LAYERS, ensure_ascii=False))
            .replace("__SUMMARY__", summary)
            .replace("__DATA__", json.dumps(node_link, ensure_ascii=False, separators=(",", ":"))))


# --------------------------------------------------------------------------- CLI


def summarize(g: Graph) -> str:
    counts = defaultdict(int)
    for n in g.nodes.values():
        counts[n["layer"]] += 1
    lean_used = {s for s, t, k in g.edges if k == "formalizes"}
    lean_total = counts["lean"]
    return (f"{counts['statement']} dissertation statements, {lean_total} Lean declarations "
            f"({len(lean_used)} cited directly by a statement), {counts['python']} Python definitions, "
            f"{counts['registry']} registry results bridging Lean and Python.")


def generate() -> tuple[str, str, dict, str]:
    py_nodes, py_edges = python_graph()
    g, report = build_graph(load_lean(), py_nodes, py_edges)
    node_link = g.to_node_link()
    summary = summarize(g)
    js = json.dumps(node_link, indent=1, ensure_ascii=False, sort_keys=True) + "\n"
    return js, render_html(node_link, summary), report, summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--refresh-lean", action="store_true",
                        help="re-export data/lean_decl_graph.json from the built Lean project first")
    parser.add_argument("--check", action="store_true", help="fail if committed outputs are stale")
    args = parser.parse_args(argv)

    if args.refresh_lean:
        export_lean()
    js, html, report, summary = generate()
    print(summary)
    status = 0
    for name, axioms in report["tainted"]:
        print(f"error: {name} depends on non-standard axioms {axioms}", file=sys.stderr)
        status = 1
    for ident, sym in report["missing_lean"]:
        print(f"error: {ident}: Lean symbol {sym!r} not in the Lean export", file=sys.stderr)
        status = 1
    for ident, ref in report["missing_python"]:
        print(f"error: {ident}: Python reference {ref!r} not found", file=sys.stderr)
        status = 1
    if args.check:
        for path, text in ((OUT_JSON, js), (OUT_HTML, html)):
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                print(f"{path.relative_to(ROOT)} is stale; run python scripts/analysis/dependency_graph.py", file=sys.stderr)
                status = 1
    else:
        OUT_JSON.write_text(js, encoding="utf-8")
        OUT_HTML.write_text(html, encoding="utf-8")
        print(f"wrote {OUT_JSON.relative_to(ROOT)} and {OUT_HTML.relative_to(ROOT)}")
    return status


if __name__ == "__main__":
    raise SystemExit(main())
