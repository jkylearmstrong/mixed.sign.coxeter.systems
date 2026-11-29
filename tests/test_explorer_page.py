"""The in-browser Shinylive explorer (website/explorer.qmd) computes principal elements
with its own numpy code. Check that code against the package on a few presets."""

from __future__ import annotations

import math
from collections import deque
from pathlib import Path

import numpy as np
import pytest

from mixed_sign_coxeter import MixedSignCoxeterGraph

PAGE = Path(__file__).resolve().parents[1] / "website" / "explorer.qmd"


@pytest.fixture(scope="module")
def page() -> dict:
    text = PAGE.read_text(encoding="utf-8")
    code = text[text.index("def build_B") : text.index("app_ui =")]
    namespace: dict = {"np": np, "math": math, "deque": deque}
    exec(code, namespace)  # noqa: S102 - the repository's own page code
    return namespace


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
def test_principal_element_matches_package(page, signs, edges):
    n = len(signs)
    weights = {(a, b): 3 for a, b in edges}
    graph = MixedSignCoxeterGraph(signs, weights)
    B = page["build_B"](signs, [(a, b, 3.0) for a, b in edges])
    orders = [list(range(n)), list(reversed(range(n)))]
    for order in orders:
        _, w_page = page["principal_element"](B, order)
        w_pkg = np.array(graph.principal_element(order), dtype=float)
        assert np.allclose(w_page, w_pkg, atol=1e-9), order


def test_example_3_33_spectral_radii(page):
    signs = [1, 1, 1, -1, 1, -1]
    edges = [(0, 1, 3.0), (0, 2, 3.0), (2, 3, 3.0), (1, 3, 3.0), (1, 5, 3.0), (3, 4, 3.0), (4, 5, 3.0)]
    B = page["build_B"](signs, edges)
    rho = {
        tuple(order): max(abs(np.linalg.eigvals(page["principal_element"](B, order)[1])))
        for order in ([0, 1, 2, 3, 4, 5], [0, 3, 5, 1, 2, 4])
    }
    assert rho[(0, 1, 2, 3, 4, 5)] == pytest.approx(3.05129, abs=1e-4)
    assert rho[(0, 3, 5, 1, 2, 4)] == pytest.approx(5.55193, abs=1e-4)
