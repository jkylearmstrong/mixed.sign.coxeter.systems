"""The in-browser Shinylive explorer (website/explorer.qmd) computes principal elements
with ``mixed_sign_coxeter.numeric``, copied into the page by Quarto. Check that module
against the exact package on a few presets, and that the page still includes it."""

from __future__ import annotations

import ast
from pathlib import Path

import numpy as np
import pytest

from mixed_sign_coxeter import MixedSignCoxeterGraph, numeric

ROOT = Path(__file__).resolve().parents[1]
PAGE = ROOT / "website" / "explorer.qmd"
MODULE = "src/mixed_sign_coxeter/numeric.py"


def test_page_ships_the_package_module():
    text = PAGE.read_text(encoding="utf-8")
    assert "## file: numeric.py\n{{< include ../" + MODULE + " >}}" in text
    imported = text.split("from numeric import ")[1].splitlines()[0].split(", ")
    assert all(callable(getattr(numeric, name)) for name in imported)


def test_module_needs_only_numpy():
    """Pyodide gets this one file, so it must not import SymPy or the rest of the package."""
    tree = ast.parse((ROOT / MODULE).read_text(encoding="utf-8"))
    imports = [n for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom))]
    names = {a.name for n in imports if isinstance(n, ast.Import) for a in n.names}
    names |= {n.module for n in imports if isinstance(n, ast.ImportFrom)}
    assert names <= {"__future__", "math", "collections", "collections.abc", "numpy"}


@pytest.mark.parametrize(
    ("signs", "edges"),
    [
        ([1, 1, 1, -1, 1, -1],
         [(0, 1), (0, 2), (2, 3), (1, 3), (1, 5), (3, 4), (4, 5)]),
        ([1, 1, -1], [(0, 1), (1, 2)]),
        ([1, -1, 1, -1], [(0, 1), (1, 2), (2, 3), (0, 3)]),
        ([-1, -1, -1], [(0, 1), (1, 2), (0, 2)]),
    ],
)
def test_principal_element_matches_package(signs, edges):
    n = len(signs)
    weights = {(a, b): 3 for a, b in edges}
    graph = MixedSignCoxeterGraph(signs, weights)
    B = numeric.label_form(signs, [(a, b, 3.0) for a, b in edges])
    orders = [list(range(n)), list(reversed(range(n)))]
    for order in orders:
        w_page = numeric.principal_matrix(B, order)
        w_pkg = np.array(graph.principal_element(order), dtype=float)
        assert np.allclose(w_page, w_pkg, atol=1e-9), order


def test_example_3_33_spectral_radii():
    signs = [1, 1, 1, -1, 1, -1]
    edges = [(0, 1, 3.0), (0, 2, 3.0), (2, 3, 3.0), (1, 3, 3.0), (1, 5, 3.0), (3, 4, 3.0), (4, 5, 3.0)]
    B = numeric.label_form(signs, edges)
    rho = {
        tuple(order): max(abs(np.linalg.eigvals(numeric.principal_matrix(B, order))))
        for order in ([0, 1, 2, 3, 4, 5], [0, 3, 5, 1, 2, 4])
    }
    assert rho[(0, 1, 2, 3, 4, 5)] == pytest.approx(3.05129, abs=1e-4)
    assert rho[(0, 3, 5, 1, 2, 4)] == pytest.approx(5.55193, abs=1e-4)
