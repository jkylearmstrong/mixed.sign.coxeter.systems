"""Orbits between mirrors, the spiral in rank four, and mutations (mirrors.py)."""

from itertools import product

import numpy as np
import pytest
import sympy as sp

from mixed_sign_coxeter import MixedSignCoxeterGraph, mutate, reflection_path, spiral_coordinate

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
