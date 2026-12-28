"""Exact checks of the graph-growth formulas proved in Lean (GraphGrowth.lean)."""

from __future__ import annotations

import random

import pytest
import sympy as sp

from mixed_sign_coxeter import cycle_graph, edge_addition, node_addition, path_graph

R = sp.Rational


def random_form(rng: random.Random, n: int) -> sp.Matrix:
    B = sp.zeros(n, n)
    for i in range(n):
        B[i, i] = 2 * rng.choice([-1, 1])
        for j in range(i):
            if rng.random() < 0.6:
                B[i, j] = B[j, i] = -2 * R(rng.randint(-4, 4), 4)
    return B


def without(B: sp.Matrix, *nodes: int) -> sp.Matrix:
    keep = [k for k in range(B.shape[0]) if k not in nodes]
    return B.extract(keep, keep)


# A pair joined by a cosine-1 edge is singular, alone or next to an isolated node.
SINGULAR = [
    sp.Matrix([[2, -2], [-2, 2]]),
    sp.Matrix([[2, -2, 0], [-2, 2, 0], [0, 0, -2]]),
]


@pytest.mark.parametrize("seed", range(12))
def test_edge_determinant_without_inverse(seed):
    """Lean ``setEdge_det``: holds for singular B too."""
    rng = random.Random(seed)
    forms = [random_form(rng, rng.randint(2, 5)), *SINGULAR]
    for B in forms:
        i, j = rng.sample(range(B.shape[0]), 2)
        c = R(rng.randint(1, 4), 4)
        new = B.copy()
        new[i, j] = new[j, i] = B[i, j] - 2 * c
        expected = B.det() - 4 * c * B.adjugate()[i, j] - 4 * c**2 * without(B, i, j).det()
        assert new.det() == expected
        if B.det() != 0:
            assert edge_addition(B, i, j, c)[1] == expected


@pytest.mark.parametrize("seed", range(12))
def test_node_determinant_without_inverse(seed):
    """Lean ``addNode_det``: holds for singular B too."""
    rng = random.Random(100 + seed)
    for B in [random_form(rng, rng.randint(1, 4)), *SINGULAR]:
        n = B.shape[0]
        c = sp.Matrix([R(rng.randint(-4, 4), 4) for _ in range(n)])
        sign = rng.choice([-1, 1])
        new = B.row_join(-2 * c).col_join((-2 * c).T.row_join(sp.Matrix([[2 * sign]])))
        expected = 2 * sign * B.det() - 4 * (c.T * B.adjugate() * c)[0, 0]
        assert new.det() == expected
        if B.det() != 0:
            assert node_addition(B, sign, list(c))[2] == expected


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_cycle_determinant(n):
    """Lean ``cycle_det``: det C = det P - 4d prod(2 c_k) - 4 d^2 det P'."""
    rng = random.Random(n)
    for _ in range(4):
        signs = [rng.choice([-1, 1]) for _ in range(n)]
        c = [R(rng.randint(-4, 4), 4) for _ in range(n - 1)]
        d = R(rng.randint(-4, 4), 4)
        P = path_graph(signs, c).B
        expected = P.det() - 4 * d * sp.prod([2 * x for x in c]) - 4 * d**2 * without(P, 0, n - 1).det()
        assert cycle_graph(signs, [*c, d]).B.det() == expected
