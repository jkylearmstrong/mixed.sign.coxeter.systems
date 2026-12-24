"""Rank 2: alternating words, and the Fibonacci-type powers of a mixed-sign pair.

For the graph A_2(+, -)[m] put a = 2 cos(pi / m) (a = 2 for m = oo). The generalized
Fibonacci numbers G_0 = 0, G_1 = 1, G_{n+2} = a G_{n+1} + G_n give every power of the
principal element (Example 3.16 is the case m = 3):

    (s_0 s_1)^k = (-1)^k [[G_{2k+1}, G_{2k}], [G_{2k}, G_{2k-1}]]   for k >= 1.

Lean: ``a2_pm_3_fibonacci_powers`` (m = 3) and ``rank2Graph_pm_inf_pell_powers`` (m = oo).
"""

from __future__ import annotations

import sympy as sp

from .mixed_sign import WeightLike, _edge_entry, _parse_weight


def alternating_word(length: int, first: int = 0, last: int = 1) -> list[int]:
    """The word of the given length that alternates ``first`` and ``last`` and ends in ``last``.

    These are the only reduced words in two generators. Pass the result to
    ``evaluate_word``.

    >>> alternating_word(3)
    [1, 0, 1]
    """
    if length < 0:
        raise ValueError("length must be >= 0.")
    return [last if (length - 1 - k) % 2 == 0 else first for k in range(length)]


def generalized_fibonacci(a: object, n: int) -> sp.Expr:
    """G_n(a), where G_0 = 0, G_1 = 1 and G_{n+2} = a G_{n+1} + G_n.

    a = 1 gives the Fibonacci numbers, a = 2 the Pell numbers, and a symbol the
    Fibonacci polynomials.
    """
    if n < 0:
        raise ValueError("n must be >= 0.")
    a = sp.sympify(a)
    g, h = sp.Integer(0), sp.Integer(1)
    for _ in range(n):
        g, h = h, sp.expand(a * h + g)
    return g


def pell(n: int) -> sp.Expr:
    """The Pell number P_n: 0, 1, 2, 5, 12, 29, 70, ..."""
    return generalized_fibonacci(2, n)


def mixed_rank_two_power(m: WeightLike, k: int) -> sp.Matrix:
    """(s_0 s_1)^k for A_2(+, -)[m] and k >= 0, from the closed form instead of multiplying.

    The entries grow exponentially in k for m >= 3, so the group is infinite; for m = 2
    the reflections commute and the powers are +-I.

    >>> mixed_rank_two_power(3, 3)
    Matrix([
    [-13, -8],
    [ -8, -5]])
    """
    if k < 0:
        raise ValueError("k must be >= 0.")
    if k == 0:
        return sp.eye(2)
    a = -_edge_entry(_parse_weight(m))
    g = [generalized_fibonacci(a, n) for n in (2 * k - 1, 2 * k, 2 * k + 1)]
    return (-1) ** k * sp.Matrix([[g[2], g[1]], [g[1], g[0]]])
