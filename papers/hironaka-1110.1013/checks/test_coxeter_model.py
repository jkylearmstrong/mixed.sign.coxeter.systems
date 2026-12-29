"""Checks of the statements of arXiv:1110.1013 that can be computed. See links.yml for what they mean."""

from __future__ import annotations

import itertools
import math
import random

import pytest
import sympy as sp
from coxeter_model import (
    adjacency,
    artin,
    artin_element,
    coxeter_element,
    f_map,
    gamma_graph,
    house,
    lt,
    product,
    radius,
    reflection,
    reorder,
    signature,
    twist_graph,
    u_matrix,
)

rng = random.Random(7)
GOLDEN4 = ((3 + math.sqrt(5)) / 2) ** 2


def random_graph(n: int):
    """A random connected graph: a random tree and a few more edges."""
    edges = {(rng.randrange(j), j) for j in range(1, n)}
    edges |= {e for e in itertools.combinations(range(n), 2) if rng.random() < 0.3}
    return sorted(edges)


SAMPLES = [(n, random_graph(n), [rng.choice((1, -1)) for _ in range(n)]) for n in (2, 3, 4, 4, 5, 5, 6)]


@pytest.mark.parametrize("n,edges,s", SAMPLES)
def test_artin_relations_and_form(n, edges, s):
    A, F = adjacency(n, edges), adjacency(n, edges).upper_triangular(1) - adjacency(n, edges).lower_triangular(-1)
    for i, j in itertools.combinations(range(n), 2):
        a, b = artin(n, edges, i), artin(n, edges, j)
        assert (a * b * a == b * a * b) if A[i, j] else (a * b == b * a)
    assert all(artin(n, edges, i).T * F * artin(n, edges, i) == F for i in range(n))


@pytest.mark.parametrize("n,edges,s", SAMPLES)
def test_coxeter_and_artin_elements(n, edges, s):  # 2.6, 2.8, 2.12
    U = u_matrix(n, edges, s)
    assert coxeter_element(n, edges, s) == -artin_element(n, edges, s) == -U.inv() * U.T


@pytest.mark.parametrize("n,edges,s", SAMPLES[:5])
def test_lemma_2_7(n, edges, s):
    U = u_matrix(n, edges, s)
    for c in (1, -1, sp.Rational(3, 7), 2 + sp.I):
        assert sp.simplify(product(f_map(n, edges, s, c, i) for i in range(n)) + c * U.inv() * U.T) == sp.zeros(n)
    assert all(f_map(n, edges, s, 1, i) == reflection(n, edges, s, i) for i in range(n))
    assert all(f_map(n, edges, s, -1, i) == artin(n, edges, i) ** s[i] for i in range(n))


def test_example_2_3():
    P = reflection(2, [(0, 1)], [1, -1], 0) * reflection(2, [(0, 1)], [1, -1], 1)
    assert radius(P) > 2.6  # an eigenvalue off the unit circle, so no power is 1


def test_example_2_4():
    n, edges, s = 3, [(0, 1), (0, 2), (1, 2)], [-1] * 3
    assert signature(n, edges, s) == (0, 3, 0)
    gens = [reflection(n, edges, s, i) for i in range(3)]
    group, todo = {sp.ImmutableMatrix(sp.eye(3))}, [sp.eye(3)]
    while todo:
        g = todo.pop()
        for h in (sp.ImmutableMatrix(g * r) for r in gens):
            if h not in group:
                group.add(h)
                todo.append(h)
    assert len(group) == 24
    assert signature(n, edges, [1] * 3) == (2, 0, 1)  # the affine system with the same labels


def test_theorem_2_17():
    for n, edges, s in [(5, [(0, 1), (1, 2), (2, 3), (1, 4)], [1, -1, 1, 1, -1]), (4, [(0, 1), (1, 2), (2, 3), (0, 3)], [1, 1, -1, 1])]:
        side = [0] * n
        for a, b in sorted(edges):
            side[b] = 1 - side[a]
        D = sp.diag(*[1 - 2 * c for c in side])
        flipped = [-t for t in s]
        assert all(reflection(n, edges, s, i) == D * reflection(n, edges, flipped, i) * D for i in range(n))


def test_theorem_2_18():
    """First half for bipartite graphs in bipartite order, second half for every order."""
    graphs = [(7, [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5), (2, 6)]), (6, [(i, (i + 1) % 6) for i in range(6)] + [(0, 3)]),
              (4, [(0, 1), (0, 2), (0, 3)]), (6, [(0, i) for i in range(1, 6)])]
    for n, edges in graphs:
        mu = radius(adjacency(n, edges))
        beta = house([1, 2 - mu**2, 1])
        side = {0: 0}
        while len(side) < n:
            for a, b in edges:
                if a in side:
                    side.setdefault(b, 1 - side[a])
                elif b in side:
                    side[a] = 1 - side[b]
        order = sorted(range(n), key=lambda v: side[v])
        assert radius(coxeter_element(n, reorder(edges, order), [1] * n)) == pytest.approx(beta, abs=1e-5)
        for _ in range(5):
            rng.shuffle(order)
            assert radius(coxeter_element(n, reorder(edges, order), [1] * n)) >= beta - 1e-5


def test_surfaces_of_examples_2_20_2_21_and_3_20():
    """Genus and boundary components, from the package's annulus surfaces."""
    package = pytest.importorskip("mixed_sign_coxeter")

    def surface(n, edges):
        S = package.TwistSurface(package.MixedSignCoxeterGraph("+" * n, [(min(e), max(e), 3) for e in edges]))
        return S.genus, S.boundary_components
    hexagon = [(i, (i + 1) % 6) for i in range(6)]
    assert surface(6, reorder(hexagon, [0, 2, 4, 1, 3, 5])) == (3, 2)
    square = [(i, (i + 1) % 4) for i in range(4)]
    assert surface(4, reorder(square, [0, 2, 1, 3])) == (1, 4)
    assert surface(4, square) == (2, 2)
    for m, n in itertools.product(range(1, 6), repeat=2):
        N = m + n
        assert surface(N, [(i, i + 1) for i in range(N - 1)]) == (N // 2, 1 if N % 2 == 0 else 2)


def test_twist_graphs():  # Lemma 3.11 on homology, and Remark 3.13
    for m, k in [(2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (5, 1), (6, 1)]:
        n, edges = twist_graph(m, k)
        assert artin_element(n, edges, [-1] * n) ** (k * m) == sp.eye(n)
    n, edges = twist_graph(5, 1)
    assert signature(n, edges, [-1] * n) == (2, 14, 0)


def test_corollary_3_26():
    """For even k the spectral radius of the graph is the root of the polynomial of Section 1.4."""
    for k in (2, 4):
        n, edges = gamma_graph(k)
        assert radius(coxeter_element(n, edges, [-1] * n)) == pytest.approx(house(lt(3 * k)), abs=1e-4)


def test_corollary_3_27():
    n, edges = gamma_graph(2)
    lehmer = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
    assert radius(coxeter_element(n, edges, [-1] * n)) == pytest.approx(house(lehmer), abs=1e-6)


def test_lemma_3_28():
    values = [house(lt(n)) for n in (30, 60, 120, 240)]
    assert abs(values[-1] ** 240 - math.sqrt(GOLDEN4)) < 1e-3
    assert abs(values[-1] ** (2 * 240 - 4) - GOLDEN4) < 0.12


def test_euler_characteristic_of_gamma_graphs():
    """|E(Gamma_k)| = 12k - 8."""
    for k in range(1, 8):
        assert len(gamma_graph(k)[1]) == 12 * k - 8
