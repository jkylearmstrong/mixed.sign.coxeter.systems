"""Tests for scripts/analysis/dependency_graph.py (merged dissertation / Lean / Python graph)."""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def _load(name: str, folder: str = "analysis"):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / folder / f"{name}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


dg = _load("dependency_graph")


def test_python_call_graph_resolves_methods_and_inheritance():
    nodes, edges = dg.python_graph()
    msg = "mixed_sign_coxeter.mixed_sign.MixedSignCoxeterGraph"
    rs = "mixed_sign_coxeter.reflection_system.ReflectionSystem"
    assert msg in nodes and nodes[msg]["kind"] == "class"
    assert (msg, rs) in edges  # subclass edge
    # every edge joins two package definitions
    assert all(a in nodes and b in nodes for a, b in edges)
    # a method on the subclass resolves self.<inherited method>
    callers = {a for a, _ in edges if a.startswith(msg + ".")}
    assert callers


def test_lean_export_is_sorry_free_and_standard_axioms_only():
    lean = dg.load_lean()
    decls = lean["declarations"]
    assert len(decls) > 400
    for d in decls:
        assert set(d["axioms"]) <= dg.STANDARD_AXIOMS, d["name"]


def test_lean_export_matches_sources():
    """Every exported declaration still exists at its recorded line (refresh with --refresh-lean)."""
    lean = dg.load_lean()
    stale = []
    for d in lean["declarations"]:
        if d.get("line") is None:
            continue
        path = ROOT / "lean" / (d["module"].replace(".", "/") + ".lean")
        lines = path.read_text(encoding="utf-8").splitlines()
        parts = d["name"].split(".")
        short = parts[-1]
        if any(p.startswith("inst") for p in parts) or short.startswith("to"):
            continue  # derived instances / structure-parent projections
        window = "\n".join(lines[d["line"] - 1: d["end_line"]])
        if short not in window and "instance" not in window:
            stale.append(f"{d['name']} @ {path.name}:{d['line']}")
    assert not stale, "Stale data/lean_decl_graph.json; run python scripts/analysis/dependency_graph.py --refresh-lean:\n" + "\n".join(stale[:20])


def test_every_statement_and_registry_symbol_resolves():
    py_nodes, py_edges = dg.python_graph()
    g, report = dg.build_graph(dg.load_lean(), py_nodes, py_edges)
    assert not report["tainted"]
    assert not report["missing_lean"], report["missing_lean"]
    assert not report["missing_python"], report["missing_python"]
    layers = {n["layer"] for n in g.nodes.values()}
    assert layers == {"statement", "registry", "lean", "mathlib", "python"}
    kinds = {k for _, _, k in g.edges}
    assert {"formalizes", "lean-proves", "python-checks", "lean-uses", "python-calls"} <= kinds


def test_committed_outputs_are_current():
    js, html, _, _ = dg.generate()
    assert dg.OUT_JSON.read_text(encoding="utf-8") == js, "run python scripts/analysis/dependency_graph.py"
    assert dg.OUT_HTML.read_text(encoding="utf-8") == html, "run python scripts/analysis/dependency_graph.py"
    data = json.loads(js)
    assert {"nodes", "links"} <= data.keys()


def test_comparator_challenge_set_is_current():
    mc = _load("make_challenge", "maintenance")
    assert mc.main(["--check"]) == 0, "run python scripts/maintenance/make_challenge.py (needs lake build)"
    cfg = json.loads(mc.CONFIG.read_text(encoding="utf-8"))
    assert cfg["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    challenge = (ROOT / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    for name in cfg["theorem_names"]:
        assert f"theorem {name}" in challenge
