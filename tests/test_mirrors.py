"""Orbits between mirrors, the spiral in rank four, and mutations (mirrors.py)."""

from itertools import product

import numpy as np
import pytest
import sympy as sp

from mixed_sign_coxeter import MixedSignCoxeterGraph, flip_colour, mutate, reflection_path, spiral_coordinate

RING = MixedSignCoxeterGraph("++--", [(0, 1, 3), (1, 2, 3), (2, 3, 3), (0, 3, 3)])


def fibonacci(limit):
    a, b, seen = 0, 1, {0}
    while a <= limit:
        a, b = b, a + b
        seen.add(a)
    return seen


def test_two_mirrors():
    closed = reflection_path(MixedSignCoxeterGraph.I_2(3), [1, 0], 3)
    assert closed[-1] == closed[0] and len({tuple(p) for p in closed}) == 6
    mixed = MixedSignCoxeterGraph.I_2(3, signs="+-")
    path = reflection_path(mixed, [1, 0], 5)
    assert [tuple(p) for p in path[::2]][:4] == [(1, 0), (-2, -1), (5, 3), (-13, -8)]
    assert all((p.T * mixed.B * p)[0] == 2 for p in path)


def test_ring_orbit_is_fibonacci_on_a_spiral():
    orbit = reflection_path(RING, [1, 0, 0, 0], 9)[::4]
    assert {abs(int(v)) for p in orbit for v in p} <= fibonacci(10**6)
    mu, z = spiral_coordinate(RING, orbit)
    golden = (1 + 5**0.5) / 2
    assert mu**3 == pytest.approx(golden**6)
    assert np.allclose(z, mu ** np.arange(len(orbit)))


def test_no_spiral_with_three_mirrors():
    for edges in ([(0, 1, 3), (1, 2, 3)], [(0, 1, 3), (1, 2, 3), (0, 2, 3)]):
        for signs in product((1, -1), repeat=3):
            w = np.array(MixedSignCoxeterGraph(signs, edges).principal_element().tolist(), dtype=float)
            # near |mu| = 1 repeated roots are perturbed, so only look clearly outside the circle
            assert all(abs(mu.imag) < 1e-6 for mu in np.linalg.eigvals(w) if abs(mu) > 1.01)


def test_mutations():
    a, b, c, d, e, f = sp.symbols("a:f")
    U = sp.Matrix([[1, a, b, c], [0, -1, d, e], [0, 0, 1, f], [0, 0, 0, -1]])
    left = mutate(mutate(mutate(U, 0), 1), 0).expand()
    assert left == mutate(mutate(mutate(U, 1), 0), 1).expand()
    moved = mutate(U, 1).expand()
    assert moved.is_upper and [moved[i, i] for i in range(4)] == [1, 1, -1, -1]


STAR = MixedSignCoxeterGraph("++++", [(0, 1, 3), (0, 2, 3), (0, 3, 3)])
HEXAGON = MixedSignCoxeterGraph("+" * 6, [(i, (i + 1) % 6, 3) for i in range(6)])


@pytest.mark.parametrize("graph", [MixedSignCoxeterGraph.I_2(3), MixedSignCoxeterGraph.A_n(5), STAR, HEXAGON])
def test_colour_flip(graph):
    x = sp.Symbol("x")
    dual, (black, white) = flip_colour(graph), graph.bipartition()
    assert flip_colour(dual).B == graph.B and dual.edges == graph.edges
    order = graph.bipartite_principal_order()
    U, V = graph.howlett_U(order), dual.howlett_U(order)
    assert U.T - U == V.T - V  # the surface side does not change
    Q = sp.diag(*[1] * len(black), *[sp.I] * len(white))
    assert (Q * U * Q - V.multiply_elementwise(sp.eye(U.rows)) - sp.I * (V - sp.diag(*V.diagonal()))).expand().is_zero_matrix
    # classical (x+1)^2 - x mu^2 and dual (x+1)^2 + x mu^2, for the squares mu^2 of the edge matrix
    N = U[: len(black), len(black) :]
    for form, sign in ((U, 1), (V, -1)):
        q = len(white)
        left = (x * form + form.T).det() * (x + 1) ** q
        right = (x + 1) ** len(black) * (sign * (x + 1) ** 2 * sp.eye(q) - x * N.T * N).det()
        assert sp.expand(left - right) == 0
    # flipping the other colour instead gives the same reflections, up to the matrix D of the colours
    D = sp.diag(*[-1 if i in white else 1 for i in range(len(graph.signs))])
    other = flip_colour(graph, black)
    assert D * other.B * D == -dual.B
    assert [D * s * D for s in other.generators()] == dual.generators()


def test_colour_flip_needs_a_colouring():
    triangle = MixedSignCoxeterGraph("+++", [(0, 1, 3), (1, 2, 3), (0, 2, 3)])
    with pytest.raises(ValueError):
        flip_colour(triangle)
    with pytest.raises(ValueError):
        flip_colour(triangle, [0, 1])
    assert flip_colour(triangle, [2]).signs == (1, 1, -1)
