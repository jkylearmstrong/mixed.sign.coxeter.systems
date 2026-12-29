"""The joins on small examples: every signed graph with 2 to 4 vertices, computed on both sides."""

from __future__ import annotations

import itertools
import sys
from pathlib import Path

import pytest
import sympy as sp

sys.path.append(str(Path(__file__).resolve().parents[2] / "hironaka-1110.1013" / "checks"))
from coxeter_model import (  # noqa: E402
    adjacency,
    artin_element,
    coxeter_element,
    radius,
    signature,
    twist_graph,
    u_matrix,
)

package = pytest.importorskip("mixed_sign_coxeter")


def graphs(sizes=(2, 3, 4)):
    for n in sizes:
        pairs = list(itertools.combinations(range(n), 2))
        for r in range(len(pairs) + 1):
            for edges in itertools.combinations(pairs, r):
                for s in itertools.product((1, -1), repeat=n):
                    yield n, list(edges), list(s)


def penner(n, edges):
    """The product of 1 + e_a i(a, .), with unsigned crossings."""
    A, P = adjacency(n, edges), sp.eye(n)
    for a in range(n):
        F = sp.eye(n)
        F[a, :] += A[a, :]
        P = P * F
    return P


def test_form_and_coxeter_element():
    for n, edges, s in graphs((2, 3)):
        G = package.MixedSignCoxeterGraph("".join("+" if t > 0 else "-" for t in s), [(a, b, 3) for a, b in edges])
        U = u_matrix(n, edges, s)
        assert sp.Matrix(G.B) == U + U.T
        assert sp.Matrix(G.principal_element()) == coxeter_element(n, edges, s)


def test_penner_product_and_its_condition():
    held, failed = 0, 0
    for n, edges, s in graphs():
        if not edges or any(s[a] == s[b] for a, b in edges):
            continue
        same = artin_element(n, edges, s) == penner(n, edges)
        if all(s[a] == 1 for a, b in edges):
            assert same
            held += 1
        elif not same:
            failed += 1
    assert held > 20 and failed > 20
    square = (4, [(0, 1), (1, 2), (2, 3), (0, 3)], [1, -1, 1, -1])
    assert (artin_element(*square).trace(), penner(*square[:2]).trace()) == (7, 9)


def test_column_sum_bound_with_either_sign_first():
    for n, edges, s in graphs():
        if edges and all(s[a] != s[b] for a, b in edges) and len({s[a] for a, b in edges}) == 1:
            P = penner(n, edges)
            assert radius(coxeter_element(n, edges, s)) <= max(sum(P[:, j]) for j in range(n)) + 1e-9


def test_statements_that_do_not_carry_across():
    assert radius(coxeter_element(2, [(0, 1)], [1, -1])) == pytest.approx(2.618034)
    path = (3, [(0, 1), (1, 2)], [1, 1, -1])
    assert radius(coxeter_element(*path)) == pytest.approx(1, abs=1e-4)
    assert signature(*path) == (2, 1, 0)
    n, edges = twist_graph(5, 1)
    assert signature(n, edges, [-1] * n) == (2, 14, 0)
    assert artin_element(n, edges, [-1] * n) ** 5 == sp.eye(n)
