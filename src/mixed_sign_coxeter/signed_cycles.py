"""Signed cycles as annular braids, and the 2x2 integer matrix that decides them.

Folding the surface of a signed ``n``-cycle gives an annulus with ``n`` marked points, and the
twist product becomes a braid with one signed half twist per node. Its mapping torus also fibers
in the other direction, over the circle of the annulus, with a four-punctured sphere as fiber.
``cycle_monodromy`` is the monodromy of that second fibration. See notebooks/04-signed-cycles.qmd.
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

import sympy as sp

from .reflection_system import ReflectionSystem


def interpolated_generator(system: ReflectionSystem, i: int, c: Any) -> sp.Matrix:
    """``f_i(c) = I - e_i (row i of U + c U^T) / u_ii``, with ``(f_i - 1)(f_i + c) = 0``.

    ``c = 1`` gives the reflection ``s_i`` and ``c = -1`` gives the signed Dehn twist ``t_i``.
    """
    U = system.howlett_U()
    F = sp.eye(system.n)
    F[i, :] = F[i, :] - (U + c * U.T)[i, :] / U[i, i]
    return F


def cycle_monodromy(signs: Sequence[int]) -> sp.Matrix:
    """The product over the cycle of ``[[1, 0], [2, 1]]`` (sign +) and ``[[1, 2], [0, 1]]`` (sign -)."""
    M = sp.eye(2)
    for s in signs:
        M = M * (sp.Matrix([[1, 0], [2, 1]]) if s > 0 else sp.Matrix([[1, 2], [0, 1]]))
    return M


def annular_braid(signs: Sequence[int], ascents: int) -> list[int]:
    """The twist product of a signed cycle, as a word in the braid group on ``n + 1`` strands.

    The last strand is the hole of the annulus. The nodes are used in the order
    ``0, 1, ..., ascents - 1, n - 1, ..., ascents``. Up to conjugacy every order of the nodes of
    a cycle is one of these, with ``1 <= ascents <= n - 1``.
    """
    n = len(signs)
    if n < 3 or not 1 <= ascents <= n - 1:
        raise ValueError("expected n >= 3 signs and 1 <= ascents <= n - 1")
    turn = [*range(1, n), n, n]  # moves every point one step around the hole
    closing = [*turn, n - 1, *(-x for x in reversed(turn))]
    half_twists = [[i] for i in range(1, n)] + [closing]
    word: list[int] = []
    for v in [*range(ascents), *range(n - 1, ascents - 1, -1)]:
        word += half_twists[v] if signs[v] > 0 else [-x for x in reversed(half_twists[v])]
    return word


def annular_mapping_torus(signs: Sequence[int], ascents: int) -> Any:
    """The mapping torus of ``annular_braid`` as a SnapPy manifold: the closed braid and its axis."""
    import snappy  # optional: pip install -e ".[surfaces]"

    m = len(signs) + 1
    # One more strand that goes once around all the others is isotopic to the braid axis.
    axis = [*range(m, 0, -1), *range(1, m + 1)]
    return snappy.Link(braid_closure=annular_braid(signs, ascents) + axis).exterior()
