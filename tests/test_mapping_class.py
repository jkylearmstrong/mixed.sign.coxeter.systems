"""Signed Dehn-twist products of ordered graphs (mapping_class.py) and the census in data/."""

import json
import re
from pathlib import Path

import pytest
import sympy as sp

from mixed_sign_coxeter import (
    MixedSignCoxeterGraph,
    ReflectionSystem,
    TwistSurface,
    is_hyperbolic_bundle,
    ribbon_structures,
    twist_product,
)

ROOT = Path(__file__).resolve().parents[1]
x = sp.Symbol("x")
TRIANGLE = [(0, 1, 3), (0, 2, 3), (1, 2, 3)]
PAW = [*TRIANGLE, (2, 3, 3)]
K4 = [(i, j, 3) for j in range(4) for i in range(j)]


def test_twist_product_is_minus_the_coxeter_element():
    systems = [MixedSignCoxeterGraph("+-+-", K4), MixedSignCoxeterGraph.I_2(5, "+-"),
               ReflectionSystem([[3, 1, sp.Rational(1, 2)], [1, -4, 7], [sp.Rational(1, 2), 7, 5]])]
    for system in systems:
        product = sp.eye(system.n)
        for s in system.generators():
            product = product * s
        assert sp.simplify(twist_product(system) + product) == sp.zeros(system.n, system.n)


@pytest.mark.parametrize("signs", ["+++-", "+-+-", "----"])
@pytest.mark.parametrize("edges", [PAW, K4], ids=["paw", "K4"])
def test_homology_action_extends_the_twist_product(signs, edges):
    graph = MixedSignCoxeterGraph(signs, edges)
    expected = twist_product(graph).charpoly(x).as_expr() * (x - 1) ** (len(edges) + 1 - graph.n)
    for ribbon in list(ribbon_structures(graph))[:4]:
        surface = TwistSurface(graph, ribbon)
        assert sp.expand(surface.homology_action().charpoly(x).as_expr() - expected) == 0


def test_genus_and_boundary():
    for n in range(2, 7):  # a chain of n curves
        S = TwistSurface(MixedSignCoxeterGraph.A_n(n))
        assert (S.genus, S.boundary_components) == (n // 2, 1 + n % 2)


def test_stretch_estimate():
    assert TwistSurface(MixedSignCoxeterGraph.A_n("+-")).stretch_estimate() == pytest.approx((3 + 5**0.5) / 2)
    # (+,+,-): spectral radius 1, stretch factor the root 2.2966... of x^4 - 2x^3 - 2x + 1
    assert TwistSurface(MixedSignCoxeterGraph.A_n("++-")).stretch_estimate() == pytest.approx(2.29663, abs=1e-3)
    assert TwistSurface(MixedSignCoxeterGraph.A_n("+++")).stretch_estimate() is None


def test_rejects_graphs_without_a_surface():
    with pytest.raises(ValueError, match="simply-laced"):
        TwistSurface(MixedSignCoxeterGraph.I_2(4, "+-"))
    with pytest.raises(ValueError, match="connected"):
        TwistSurface(MixedSignCoxeterGraph("+-"))
    with pytest.raises(ValueError, match="ribbon"):
        TwistSurface(MixedSignCoxeterGraph.A_n("+-"), [[0], []])


def _elementary_divisors(M):
    from sympy.matrices.normalforms import smith_normal_form

    D = smith_normal_form(M, domain=sp.ZZ)
    return sorted(abs(int(D[i, i])) for i in range(M.rows) if abs(D[i, i]) != 1)


@pytest.mark.parametrize("signs", ["+++-", "+--+", "----"])
def test_mapping_torus_has_the_predicted_homology(signs):
    """H_1 of the mapping torus of phi^k is Z + coker(phi_*^k - 1); this pins the twist order."""
    pytest.importorskip("snappy")
    for edges in (PAW, K4):
        surface = TwistSurface(MixedSignCoxeterGraph(signs, edges))
        A = surface.homology_action()
        for k in (1, 2, 3):
            found = [int(d) for d in surface.mapping_torus(k).homology().elementary_divisors()]
            torsion = sp.diag(*[d for d in found if d]) if any(found) else sp.eye(1)
            expected = _elementary_divisors(A**k - sp.eye(A.rows))
            assert found.count(0) == expected.count(0) + 1
            assert _elementary_divisors(torsion) == [d for d in expected if d]


def test_hyperbolic_examples():
    pytest.importorskip("snappy")
    figure_eight = TwistSurface(MixedSignCoxeterGraph.A_n("+-"))
    assert is_hyperbolic_bundle(figure_eight)
    assert float(figure_eight.mapping_torus().volume()) == pytest.approx(2.0298832128)
    assert not is_hyperbolic_bundle(TwistSurface(MixedSignCoxeterGraph.A_n("++")))


def test_census_counts():
    census = json.loads((ROOT / "data" / "pseudo_anosov_census.json").read_text(encoding="utf-8"))
    count = {}
    for row in census["exhaustive"]:
        count[row["nodes"]] = count.get(row["nodes"], 0) + row["count"]
    expected = {}
    for n, graphs in {2: [[(0, 1, 3)]], 3: [TRIANGLE, *([p for p in TRIANGLE if p != e] for e in TRIANGLE)]}.items():
        expected[n] = 2**n * sum(len(list(ribbon_structures(MixedSignCoxeterGraph("+" * n, g)))) for g in graphs)
    assert {n: count[n] for n in expected} == expected
    assert census["mixed_not_hyperbolic"] == []


def test_notebooks_define_no_functions():
    for page in (ROOT / "notebooks").glob("*.qmd"):
        cells = re.findall(r"(?ms)^```\{python\}\n(.*?)^```", page.read_text(encoding="utf-8"))
        assert cells and not any(re.search(r"(?m)^\s*(?:def|class)\s", c) for c in cells), page.name
