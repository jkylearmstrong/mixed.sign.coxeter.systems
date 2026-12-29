"""Signed cycles as annular braids (signed_cycles.py), and the census in data/."""

import json
from itertools import product
from pathlib import Path

import numpy as np
import pytest
import sympy as sp

from mixed_sign_coxeter import (
    MixedSignCoxeterGraph,
    annular_braid,
    annular_mapping_torus,
    cycle_monodromy,
    interpolated_generator,
    twist_matrix,
)

ROOT = Path(__file__).resolve().parents[1]
c = sp.symbols("c", nonzero=True)


@pytest.mark.parametrize("signs", ["++++", "+-++", "+-+-"])
def test_family_joins_reflections_and_twists(signs):
    graph = MixedSignCoxeterGraph(signs, [(0, 1, 3), (1, 2, 3), (2, 3, 3), (0, 3, 3)])
    U, f = graph.howlett_U(), [interpolated_generator(graph, i, c) for i in range(4)]
    for i in range(4):
        assert f[i].subs(c, 1) == graph.generators()[i]
        assert f[i].subs(c, -1) == twist_matrix(graph, i)
        assert ((f[i] - sp.eye(4)) * (f[i] + c * sp.eye(4))).expand() == sp.zeros(4)
    assert (f[0] * f[1] * f[2] * f[3] + c * U.inv() * U.T).expand() == sp.zeros(4)


def test_braid_relation_needs_equal_signs_or_the_twist_value():
    same, mixed = MixedSignCoxeterGraph.A_n("++"), MixedSignCoxeterGraph.A_n("+-")
    a, b = (interpolated_generator(same, i, c) for i in range(2))
    assert (a * b * a - b * a * b).expand() == sp.zeros(2)
    a, b = (interpolated_generator(mixed, i, c) for i in range(2))
    gap = (a * b.inv() * a - b.inv() * a * b.inv()).applyfunc(sp.simplify)
    assert gap.subs(c, -1) == sp.zeros(2)
    assert gap.subs(c, 1) != sp.zeros(2)
    assert (a * b * a - b * a * b).subs(c, 1) != sp.zeros(2)


def test_monodromy_is_anosov_exactly_for_both_signs():
    for n in range(3, 9):
        for signs in product((1, -1), repeat=n):
            assert (cycle_monodromy(signs).trace() > 2) == (len(set(signs)) == 2)


def _burau(word, strands, t=0.37):
    M = np.eye(strands)
    for x in word:
        A = np.eye(strands)
        i = abs(x) - 1
        A[i : i + 2, i : i + 2] = [[1 - t, t], [1, 0]]
        M = M @ (A if x > 0 else np.linalg.inv(A))
    return M


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_half_twists_satisfy_the_cyclic_braid_relations(n):
    turn = [*range(1, n), n, n]
    g = [_burau([i], n + 1) for i in range(1, n)]
    g.append(_burau([*turn, n - 1, *(-x for x in reversed(turn))], n + 1))
    for i in range(n):
        for j in range(i):
            if (i - j) % n in (1, n - 1):
                assert np.allclose(g[i] @ g[j] @ g[i], g[j] @ g[i] @ g[j])
            else:
                assert np.allclose(g[i] @ g[j], g[j] @ g[i])


def test_annular_braid_input():
    assert annular_braid([1, -1, 1], 2)[:2] == [1, -2]
    with pytest.raises(ValueError, match="ascents"):
        annular_braid([1, 1, 1], 3)


def test_volume_is_twice_the_punctured_torus_bundle():
    snappy = pytest.importorskip("snappy")
    for ascents in (1, 2, 3):
        volume = annular_mapping_torus([1, 1, -1, 1], ascents).volume()
        assert float(volume) == pytest.approx(2 * float(snappy.Manifold("b++LLLLRRLL").volume()), abs=1e-6)


def test_census_agrees_with_the_theorem():
    census = json.loads((ROOT / "data" / "signed_cycle_census.json").read_text(encoding="utf-8"))
    for key in ("braids", "surfaces"):
        assert all(r["mixed"] == r["hyperbolic"] for r in census[key])
        for n in {r["nodes"] for r in census[key]}:
            assert sum(r["count"] for r in census[key] if r["nodes"] == n) == (n - 1) * 2**n
    assert census["volumes"]["checked"] == census["volumes"]["within_1e-9"]
