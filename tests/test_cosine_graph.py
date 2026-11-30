"""Cosine-weighted graphs and the rank-3 mixed-sign results (CosineGraph.lean)."""

from __future__ import annotations

import itertools

import numpy as np
import pytest
import sympy as sp

from mixed_sign_coxeter import (
    CosineCoxeterGraph,
    MixedSignCoxeterGraph,
    rank3_det,
    rank3_is_degenerate,
    rank3_mixed_signature,
)

MIXED = [s for s in itertools.product([1, -1], repeat=3) if 1 in s and -1 in s]


def test_specialization_preserves_form():
    for g in [
        MixedSignCoxeterGraph.example_3_33(),
        MixedSignCoxeterGraph(["+", "-", "+"], [(0, 1, 4), (1, 2, "oo"), (0, 2, 5)]),
    ]:
        assert CosineCoxeterGraph.from_graph(g).B == g.B


def test_from_angles_matches_labels():
    g = CosineCoxeterGraph.from_angles(["+", "-"], {(0, 1): sp.pi / 3})
    assert g.B == MixedSignCoxeterGraph(["+", "-"], [(0, 1, 3)]).B


def test_rejects_cosines_outside_unit_interval():
    for bad in (-sp.Rational(3, 2), 2):
        with pytest.raises(ValueError):
            CosineCoxeterGraph(["+", "+"], {(0, 1): bad})


def test_rank3_det_formula_all_patterns():
    x, y, z = sp.symbols("x y z", real=True)
    for signs in itertools.product([1, -1], repeat=3):
        B = sp.Matrix(
            [[2 * signs[0], -2 * x, -2 * z], [-2 * x, 2 * signs[1], -2 * y], [-2 * z, -2 * y, 2 * signs[2]]]
        )
        d0, d1, d2 = signs
        expected = 8 * (d0 * d1 * d2 - d0 * y**2 - d1 * z**2 - d2 * x**2 - 2 * x * y * z)
        assert sp.expand(B.det() - expected) == 0


@pytest.mark.parametrize("signs", MIXED)
def test_rank3_signature_on_grid(signs):
    """Signature is (#plus, #minus, 0) except on the proved degenerate locus."""
    grid = [sp.Rational(k, 4) for k in range(-4, 5)]
    for x, y, z in itertools.product(grid, repeat=3):
        g = CosineCoxeterGraph(signs, {(0, 1): x, (1, 2): y, (0, 2): z})
        det = rank3_det(g)
        assert sp.simplify(det - g.B.det()) == 0
        d = signs[0] * signs[1] * signs[2]
        assert d * det >= 0
        assert (det == 0) == rank3_is_degenerate(g)
        ev = np.linalg.eigvalsh(np.array(g.B.tolist(), dtype=float))
        numeric = (int((ev > 1e-9).sum()), int((ev < -1e-9).sum()), int((abs(ev) <= 1e-9).sum()))
        assert numeric == rank3_mixed_signature(g).as_tuple()


def test_two_minus_degenerate_segment_is_realized_by_graphs():
    """(+,-,-) with m = oo between the minus nodes and equal labels to the plus node."""
    for m in (3, 4, 5, "oo"):
        g = MixedSignCoxeterGraph(["+", "-", "-"], [(1, 2, "oo"), (0, 1, m), (0, 2, m)])
        assert sp.simplify(g.B.det()) == 0
        assert g.signature().as_tuple() == (1, 1, 1)
        assert rank3_is_degenerate(CosineCoxeterGraph.from_graph(g))


def test_one_minus_degenerate_locus_is_a_point_for_labels():
    g = CosineCoxeterGraph(["+", "+", "-"], {(0, 1): 1})
    assert rank3_is_degenerate(g)
    for c in (sp.Rational(1, 2), 1):
        assert not rank3_is_degenerate(CosineCoxeterGraph(["+", "+", "-"], {(0, 1): 1, (1, 2): c, (0, 2): c}))


def test_one_minus_degenerate_locus_is_a_segment_with_negative_cosines():
    """With c(0, 1) = 1 the plus pair degenerates along c(1, 2) = -c(0, 2)."""
    for c in (sp.Rational(1, 4), sp.Rational(1, 2), 1):
        g = CosineCoxeterGraph(["+", "+", "-"], {(0, 1): 1, (1, 2): -c, (0, 2): c})
        assert g.B.det() == 0
        assert rank3_is_degenerate(g)
        assert rank3_mixed_signature(g).as_tuple() == (1, 1, 1)


def test_cosine_minus_one_edge():
    """c(i, j) = -1 (angle pi) is degenerate too: (-,-,+) needs c(1, 2) = -c(0, 2)."""
    g = CosineCoxeterGraph(["-", "-", "+"], {(0, 1): -1, (1, 2): -sp.Rational(1, 3), (0, 2): sp.Rational(1, 3)})
    assert g.B.det() == 0
    assert rank3_is_degenerate(g)
    assert CosineCoxeterGraph.from_angles(["+", "-"], {(0, 1): sp.pi}).cosine(0, 1) == -1


def test_mixed_sign_rigidity_fails_in_rank_four():
    """Rank-3 mixed signatures are fixed (rank3_mixed_signature); rank 4 is not."""
    from fractions import Fraction

    small = {(0, 1): Fraction(1, 10), (1, 2): Fraction(1, 10), (2, 3): Fraction(1, 10)}
    large = {(0, 1): Fraction(9, 10), (1, 2): Fraction(9, 10), (2, 3): Fraction(1, 10)}
    signs = [1, 1, 1, -1]
    assert CosineCoxeterGraph(signs, small).signature().as_tuple() == (3, 1, 0)
    assert CosineCoxeterGraph(signs, large).signature().as_tuple() == (2, 2, 0)


def test_path3_cosine_signature_disk():
    """Lean allPlusPath_signature_of_lt / _of_eq / _of_gt."""
    from mixed_sign_coxeter import path3_cosine_signature

    half = sp.Rational(1, 2)
    assert path3_cosine_signature(half, half).as_tuple() == (3, 0, 0)
    assert path3_cosine_signature(sp.cos(sp.pi / 5), half).as_tuple() == (3, 0, 0)
    assert path3_cosine_signature(0, -1).as_tuple() == (2, 0, 1)
    assert path3_cosine_signature(sp.Rational(3, 5), sp.Rational(-4, 5)).as_tuple() == (2, 0, 1)
    assert path3_cosine_signature(-1, -1).as_tuple() == (2, 1, 0)
    for a, b in itertools.product(np.linspace(-1, 1, 9), repeat=2):
        a, b = sp.nsimplify(a), sp.nsimplify(b)
        g = CosineCoxeterGraph([1, 1, 1], {(0, 1): a, (1, 2): b})
        assert path3_cosine_signature(a, b) == g.signature()
