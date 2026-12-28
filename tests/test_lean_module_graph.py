"""The Lean module diagrams on the website are generated from real imports."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def _load(name: str):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / "analysis" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


graph = _load("lean_module_graph")


def test_every_module_is_placed_and_imported_by_root():
    assert graph.validate(graph.module_imports()) == []


def test_every_module_has_a_caption():
    assert set(graph.module_imports()) <= set(graph.LABELS)


def test_lean_verification_page_diagrams_are_current():
    """Run ``python scripts/analysis/lean_module_graph.py`` if this fails."""
    assert graph.main(["--check"]) == 0


def test_rendered_edges_match_imports():
    """Every import is drawn: solid inside a view, dashed from an external stub & on overview."""
    imports = graph.module_imports()
    block = graph.render(imports)
    where = graph.view_of(imports)
    crossing_pairs = set()
    for mod, deps in imports.items():
        for dep in deps:
            if where[dep] == where[mod]:
                assert block.count(f"  {dep} --> {mod}\n") == 1
            else:
                crossing_pairs.add((where[dep], where[mod]))
                assert block.count(f"  ext_{dep} -.-> {mod}\n") == 1
    for src, dst in crossing_pairs:
        assert f"| V{dst + 1}\n" in block and f"  V{src + 1} -->|" in block
    assert block.count(" --> ") == sum(1 for m, ds in imports.items() for d in ds if where[d] == where[m])
    assert block.count(" -.-> ") == sum(1 for m, ds in imports.items() for d in ds if where[d] != where[m])


def test_detail_and_reduce_options():
    """--detail lists every crossing pair; --reduce hides transitive overview edges only."""
    imports = graph.module_imports()
    where = graph.view_of(imports)
    detailed = graph.render(imports, {"detail": True})
    for mod, deps in imports.items():
        for dep in deps:
            if where[dep] != where[mod]:
                assert detailed.count(f"{dep} → {mod}") == 1

    reduced = graph.render(imports, {"reduce": True})
    assert reduced.count(" -.-> ") == sum(1 for m, ds in imports.items() for d in ds if where[d] != where[m])
    assert "reduce=true" in reduced


def test_each_module_is_owned_once():
    block = graph.render(graph.module_imports())
    for mod in graph.module_imports():
        assert block.count(f'  {mod}["') == 1


def test_no_view_has_isolated_modules():
    """Every module in every view has at least one incident edge in its view diagram."""
    imports = graph.module_imports()
    where = graph.view_of(imports)
    for _, mods in graph.VIEWS:
        view = graph.render_view(mods, imports, where)
        for mod in mods:
            has_incoming = f"--> {mod}\n" in view or f"-.-> {mod}\n" in view
            has_outgoing = f"  {mod} --> " in view
            assert has_incoming or has_outgoing, f"{mod} is isolated in its view"
