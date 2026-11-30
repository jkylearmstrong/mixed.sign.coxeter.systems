"""Tests for the owner decisions on issues #28/#46/#49 (real labels), #44 and #47."""

from fractions import Fraction

import numpy as np
import pytest

from mixed_sign_coxeter import MixedSignCoxeterGraph as G
from mixed_sign_coxeter.cosine_graph import path3_label_map


def test_non_integer_weight_is_not_called_spherical():
    # I_2(5/2) has a positive definite form but an infinite group (#46).
    g = G.I_2(Fraction(5, 2))
    assert g.signature().as_tuple() == (2, 0, 0)
    assert g.classify() == "positive definite"
    assert not g.has_integer_weights()


def test_integer_weights_keep_classical_names():
    assert G.I_2(5).classify() == "spherical"
    assert G.A_tilde(2).classify() == "affine"
    assert G.H_3().has_integer_weights()


def test_non_integer_affine_name():
    # cos^2(pi/m1) + cos^2(pi/m2) = 1 with m1 = 4, m2 = 4: B3-tilde-like path, but use 8/3:
    # cos(3 pi / 8)^2 + cos(pi / 8)^2 = 1, so the form is degenerate.
    g = G([1, 1, 1], {(0, 1): Fraction(8, 3), (1, 2): 8})
    assert g.signature().as_tuple() == (2, 0, 1)
    assert g.classify() == "positive semidefinite"


@pytest.mark.parametrize(
    "graph, expected",
    [
        (G.A_n(3), True),  # Coxeter element of A3: roots of unity
        (G.A_n(["+", "+", "-"]), True),  # Example 3.29: every eigenvalue is -1
        (G.A_tilde(2), True),  # affine: unipotent part, still on the circle
        (G.example_3_33(), False),  # rho > 1
        (G.I_2(5, ("+", "-")), False),  # mixed rank 2, m = 5: rho > 1
        (G.H_3(), True),  # non-integer coefficients: high-precision path
        (G.I_2(Fraction(5, 2)), True),  # rotation by 2 pi / (5/2): on the circle
    ],
)
def test_spectrum_on_unit_circle(graph, expected):
    assert graph.spectrum_on_unit_circle() is expected


def test_spectrum_on_unit_circle_agrees_with_spectral_radius():
    for g in [G.A_n(4), G.D_n(4), G.example_3_33(), G.A_n(["+", "-", "+", "-"])]:
        radius = g.spectral_radius()
        assert g.spectrum_on_unit_circle() == (abs(radius - 1) < 1e-9)


def test_path3_label_map_matches_signature():
    for m1, m2 in [(3, 3), (3, 5), (4, 4), (6, 3), (Fraction(5, 2), 7), (Fraction(8, 3), 8)]:
        g = G([1, 1, 1], {(0, 1): m1, (1, 2): m2})
        sig = g.signature().as_tuple()
        expected = {(3, 0, 0): 1, (2, 0, 1): 0}.get(sig, -1)
        assert int(path3_label_map(float(m1), float(m2))) == expected, (m1, m2, sig)


def test_path3_label_map_marks_m_zero_and_symmetry():
    t = np.linspace(-1, 1, 41)
    X, Y = np.meshgrid(t, t)
    cls = path3_label_map(X, Y)
    assert cls[20, 5] == -2 and cls[5, 20] == -2
    assert np.array_equal(cls, cls.T)
    assert np.array_equal(cls, cls[:, ::-1])
