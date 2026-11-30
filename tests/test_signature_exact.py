"""Issue #27: signature() must not call large-m dihedral systems affine."""

import pytest
import sympy as sp

from mixed_sign_coxeter import MixedSignCoxeterGraph as G
from mixed_sign_coxeter import ReflectionSystem


@pytest.mark.parametrize("m", [10**4, 10**5, 10**6, 10**12])
def test_large_m_dihedral_is_spherical(m):
    g = G.I_2(m)
    assert g.signature().as_tuple() == (2, 0, 0)
    assert g.classify() == "spherical"
    assert G.I_2(m, signs=("-", "-")).signature().as_tuple() == (0, 2, 0)
    assert G.I_2(m, signs=("+", "-")).signature().as_tuple() == (1, 1, 0)


@pytest.mark.parametrize(
    "edges, expected",
    [
        ({(0, 1): 4, (1, 2): 4}, (2, 0, 1)),  # C~2, entries -sqrt(2)
        ({(0, 1): 6, (1, 2): 3}, (2, 0, 1)),  # G~2, entry -sqrt(3)
        ({(0, 1): 3, (1, 2): 3, (0, 2): 3}, (2, 0, 1)),  # A~2
        ({(0, 1): 7, (1, 2): 3}, (2, 1, 0)),  # hyperbolic triangle group path
    ],
)
def test_irrational_affine_and_hyperbolic(edges, expected):
    assert G(["+", "+", "+"], edges).signature().as_tuple() == expected


def test_float_matrix_keeps_tolerance_rule():
    rs = ReflectionSystem([[2.0, -2.0 + 1e-12], [-2.0 + 1e-12, 2.0]])
    assert rs.signature().as_tuple() == (1, 0, 1)
    assert rs.signature(tol=1e-15).as_tuple() == (2, 0, 0)


def test_symbolic_matrix_is_rejected():
    x = sp.Symbol("x")
    with pytest.raises(ValueError, match="free symbols"):
        ReflectionSystem([[2, x], [x, 2]]).signature()
