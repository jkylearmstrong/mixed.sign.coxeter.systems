"""Functions that used to live in the Quarto pages: rank 2, signs, sampling and drawing."""

import itertools
import math

import numpy as np
import pytest
import sympy as sp

from mixed_sign_coxeter import (
    CosineCoxeterGraph,
    MixedSignCoxeterGraph,
    alternating_word,
    cycle_graph,
    evaluate_word,
    format_signs,
    generalized_fibonacci,
    generate_roots,
    mixed_rank_two_power,
    node_addition,
    numeric,
    path_graph,
    path_pivots,
    pell,
    random_cosine_graph,
    root_sign,
)

R = sp.Rational


def test_alternating_word():
    assert alternating_word(0) == []
    assert alternating_word(4) == [0, 1, 0, 1]
    assert alternating_word(3, 1, 0) == [0, 1, 0]
    with pytest.raises(ValueError):
        alternating_word(-1)


def test_generalized_fibonacci():
    assert [generalized_fibonacci(1, n) for n in range(10)] == [sp.fibonacci(n) for n in range(10)]
    assert [pell(n) for n in range(8)] == [0, 1, 2, 5, 12, 29, 70, 169]
    a = sp.Symbol("a")
    assert sp.expand(generalized_fibonacci(a, 4) - (a**3 + 2 * a)) == 0
    with pytest.raises(ValueError):
        pell(-1)


@pytest.mark.parametrize("m", [2, 3, 4, 5, 6, R(7, 2), sp.oo])
def test_mixed_rank_two_power_matches_multiplication(m):
    s0, s1 = MixedSignCoxeterGraph.I_2(m, signs=("+", "-")).generators()
    for k in range(4):
        assert sp.simplify((s0 * s1) ** k - mixed_rank_two_power(m, k)) == sp.zeros(2)
    with pytest.raises(ValueError):
        mixed_rank_two_power(m, -1)


def test_root_sign_along_alternating_words():
    classical, mixed = MixedSignCoxeterGraph.I_2(sp.oo), MixedSignCoxeterGraph.I_2(3, signs="+-")
    first_columns = {
        g: [root_sign(evaluate_word(g, alternating_word(k))[:, 0]) for k in range(1, 7)]
        for g in (classical, mixed)
    }
    assert first_columns[classical] == ["positive"] * 6
    assert first_columns[mixed] == ["neither", "negative", "neither", "positive", "neither", "negative"]
    assert root_sign(sp.zeros(2, 1)) == "neither"


def test_format_signs_round_trips():
    assert format_signs([1, -1, "+"]) == "(+, −, +)"
    assert format_signs([1, -1], minus="-") == "(+, -)"
    text = format_signs([1, -1, -1])
    assert MixedSignCoxeterGraph(text.strip("()").split(", ")).signs == (1, -1, -1)


def test_node_addition_and_pivots_stay_rational():
    """nsimplify used to replace fractions such as 3473/125 by products of roots."""
    rng = np.random.default_rng(3)
    for _ in range(40):
        g = random_cosine_graph(3, rng)
        if g.B.det() == 0:
            continue
        cs = [R(int(k), 10) for k in rng.integers(-9, 10, 3)]
        B, schur, det, _ = node_addition(g.B, 1, cs)
        assert schur.is_Rational and det == B.det()
    for cs in itertools.product([R(3, 7), R(-9, 11), R(8, 13)], repeat=3):
        assert all(p.is_Rational for p in path_pivots([1, -1, -1, 1], cs))


def test_random_cosine_graph():
    g = random_cosine_graph(6, np.random.default_rng(1), density=1)
    assert len(g.cosines) == 15 and all(c.is_Rational and 0 < abs(c) <= 1 for c in g.cosines.values())
    assert random_cosine_graph(6, np.random.default_rng(1), density=1).B == g.B
    assert random_cosine_graph(4, np.random.default_rng(1), density=0).cosines == {}


# ---------------------------------------------------------------- numeric


def test_numeric_forms_match_the_exact_ones():
    signs, cs = [1, -1, 1, 1], [0.5, -0.25, 1.0, 0.75]
    assert np.allclose(numeric.path_form(signs, cs[:3]), path_graph(signs, cs[:3]).B_numpy())
    assert np.allclose(numeric.cycle_form(signs, cs), cycle_graph(signs, cs).B_numpy())
    edges = [(0, 1, 4), (1, 2, math.inf), (2, 3, 5)]
    exact = MixedSignCoxeterGraph(signs, edges)
    assert np.allclose(numeric.label_form(signs, edges), exact.B_numpy())
    with pytest.raises(ValueError):
        numeric.path_form(signs, cs)
    with pytest.raises(ValueError):
        numeric.cycle_form(signs, cs[:3])
    with pytest.raises(ValueError):
        numeric.cosine_form(signs, {(1, 1): 0.5})


def test_numeric_signature_and_principal_element():
    rng = np.random.default_rng(5)
    for _ in range(15):
        g = random_cosine_graph(4, rng)
        assert numeric.form_signature(g.B_numpy()) == g.signature().as_tuple()
        order = [int(i) for i in rng.permutation(4)]
        exact = np.array(g.principal_element(order), dtype=float)
        assert np.allclose(numeric.principal_matrix(g.B_numpy(), order), exact)
        assert np.allclose(numeric.principal_matrix(3 * g.B_numpy(), order), exact)
    with pytest.raises(ValueError):
        numeric.principal_matrix(np.eye(3), [0, 1])


def test_numeric_bipartition_agrees():
    for g in (MixedSignCoxeterGraph.example_3_33(), MixedSignCoxeterGraph.A_tilde(2),
              MixedSignCoxeterGraph([1, 1, 1], [(1, 2, 3)])):
        got = numeric.bipartition(g.n, [(u, v, m) for (u, v), m in g.edges.items()])
        assert (got and tuple(map(sorted, got))) == g.bipartition()


@pytest.mark.parametrize(("m", "order"), [(3, 3), (R(7, 2), 7), (R(10, 3), 10), (sp.oo, None)])
def test_matrix_order(m, order):
    s0, s1 = MixedSignCoxeterGraph.I_2(m).generators_numpy()
    assert numeric.matrix_order(s0 @ s1, max_order=60) == order


# ---------------------------------------------------------------- plotting


@pytest.fixture
def plotting():
    pytest.importorskip("matplotlib").use("Agg")
    from mixed_sign_coxeter import plotting

    yield plotting
    plotting.plt.close("all")


def test_draw_signed_graph(plotting):
    def texts(g, **kwargs):
        return [t.get_text() for t in plotting.draw_signed_graph(g, **kwargs).texts]

    g = MixedSignCoxeterGraph("+-+-", [(0, 1, 3), (1, 2, sp.oo), (2, 3, R(5, 2))])
    assert texts(g) == ["∞", "5/2", "1(+)", "2(-)", "3(+)", "4(-)"]
    assert texts(CosineCoxeterGraph("+-", {(0, 1): 0.5}), labels=["a", "b"]) == ["0.5", "a", "b"]


def test_draw_roots(plotting):
    a2 = MixedSignCoxeterGraph.I_2(3)
    ax = plotting.draw_roots(a2)
    points = {tuple(float(line.get_data()[k][0]) for k in (0, 1))
              for line in ax.lines if line.get_marker() == "o"}
    assert points == {tuple(float(x) for x in r) for r in generate_roots(a2)[0]}
    plotting.root_legend(ax.figure)
    assert [t.get_text() for t in ax.figure.legends[0].get_texts()] == ["positive", "negative", "neither"]
    with pytest.raises(ValueError):
        plotting.draw_roots(MixedSignCoxeterGraph.A_n(3))
