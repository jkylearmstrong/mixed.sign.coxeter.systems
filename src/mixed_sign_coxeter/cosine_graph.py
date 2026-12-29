"""Cosine-weighted (angle) mixed-sign Coxeter graphs.

The bilinear form of a mixed-sign Coxeter graph only sees each edge label m through
cos(pi / m). ``CosineCoxeterGraph`` takes the edge cosines c in [-1, 1] directly
(equivalently angles theta in [0, pi], c = cos theta), matching
``lean/MixedSignCoxeter/CosineGraph.lean``. A classical label m is the case
c = cos(pi / m) in [0, 1]; c = 0 is "no edge" (m = 2) and c = 1 is m = oo. Negative
cosines give positive off-diagonal entries B[i, j] = -2c.

A positive-definite form here does not mean a finite group: the group is finite only
when the angles come from an actual finite Coxeter group (see issue #46). The
signature results below are about the form only.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from itertools import combinations, permutations

import numpy as np
import sympy as sp
from numpy.typing import ArrayLike

from .mixed_sign import MixedSignCoxeterGraph, SignLike, _parse_sign
from .reflection_system import ReflectionSystem, Signature


def _as_expr(value: object) -> sp.Expr:
    return sp.nsimplify(value) if isinstance(value, float) else sp.sympify(value)


class CosineCoxeterGraph(ReflectionSystem):
    """Signs plus symmetric edge cosines in [-1, 1] (Lean: ``CosineCoxeterGraph``).

    B[i, i] = 2 * sign(i) and B[i, j] = -2 * c(i, j).
    """

    def __init__(
        self,
        signs: Sequence[SignLike],
        cosines: Mapping[tuple[int, int], object],
    ):
        self._signs = tuple(_parse_sign(s) for s in signs)
        n = len(self._signs)
        cos_map: dict[tuple[int, int], sp.Expr] = {}
        for (a, b), c in cosines.items():
            if not (0 <= a < n and 0 <= b < n) or a == b:
                raise ValueError(f"Edge ({a}, {b}) is not an edge of a {n}-node graph.")
            key = (min(a, b), max(a, b))
            val = _as_expr(c)
            if key in cos_map and sp.simplify(cos_map[key] - val) != 0:
                raise ValueError(f"Edge {key} given two different cosines.")
            if not (val.is_real and bool(val >= -1) and bool(val <= 1)):
                raise ValueError(f"Edge cosine must lie in [-1, 1], got {c!r} on {key}.")
            if val != 0:
                cos_map[key] = val
        self._cosines = cos_map
        B = sp.zeros(n, n)
        for i in range(n):
            B[i, i] = sp.Integer(2 * self._signs[i])
        for (a, b), c in cos_map.items():
            B[a, b] = B[b, a] = -2 * c
        super().__init__(B)

    @classmethod
    def from_angles(
        cls, signs: Sequence[SignLike], angles: Mapping[tuple[int, int], object]
    ) -> CosineCoxeterGraph:
        """Build from edge angles theta in [0, pi] (c = cos theta)."""
        cos_map = {}
        for edge, theta in angles.items():
            t = _as_expr(theta)
            if not (bool(t >= 0) and bool(t <= sp.pi)):
                raise ValueError(f"Edge angle must lie in [0, pi], got {theta!r} on {edge}.")
            cos_map[edge] = sp.cos(t)
        return cls(signs, cos_map)

    @classmethod
    def from_graph(cls, graph: MixedSignCoxeterGraph) -> CosineCoxeterGraph:
        """The specialization map (Lean: ``MixedSignCoxeterGraph.toCosineGraph``)."""
        cos_map = {
            (i, j): -graph.B[i, j] / 2
            for i in range(graph.n)
            for j in range(i + 1, graph.n)
            if graph.B[i, j] != 0
        }
        return cls(graph.signs, cos_map)

    @property
    def signs(self) -> tuple[int, ...]:
        return self._signs

    @property
    def cosines(self) -> dict[tuple[int, int], sp.Expr]:
        """The nonzero edge cosines, keyed by (i, j) with i < j."""
        return dict(self._cosines)

    def cosine(self, i: int, j: int) -> sp.Expr:
        return self._cosines.get((min(i, j), max(i, j)), sp.Integer(0))

    def is_mixed(self) -> bool:
        return 1 in self._signs and -1 in self._signs


def random_cosine(rng: np.random.Generator, denominator: int = 10) -> sp.Rational:
    """A random nonzero multiple of 1/denominator in [-1, 1], as an exact rational.

    ``rng`` is a NumPy generator (``numpy.random.default_rng(seed)``).
    """
    k = int(rng.integers(1, denominator + 1))
    return sp.Rational(k if rng.random() < 0.5 else -k, denominator)


def random_cosine_graph(
    n: int, rng: np.random.Generator, density: float = 0.5, denominator: int = 10
) -> CosineCoxeterGraph:
    """A graph with random signs, for testing conjectures with exact arithmetic.

    Each pair of the n nodes is joined with probability ``density``, with a
    ``random_cosine``. To sample many thousands of graphs use ``numeric`` instead.
    """
    signs = [1 if rng.random() < 0.5 else -1 for _ in range(n)]
    return CosineCoxeterGraph(
        signs,
        {e: random_cosine(rng, denominator) for e in combinations(range(n), 2) if rng.random() < density},
    )


def rank3_det(g: CosineCoxeterGraph) -> sp.Expr:
    """Lean ``rank3_det``: 8 (d0 d1 d2 - d0 c12^2 - d1 c02^2 - d2 c01^2 - 2 c01 c12 c02)."""
    d0, d1, d2 = g.signs
    x, y, z = g.cosine(0, 1), g.cosine(1, 2), g.cosine(0, 2)
    return 8 * (d0 * d1 * d2 - d0 * y**2 - d1 * z**2 - d2 * x**2 - 2 * x * y * z)


def rank3_is_degenerate(g: CosineCoxeterGraph) -> bool:
    """Lean ``rank3_det_eq_zero_iff``, for mixed signs.

    det B = 0 iff the edge joining the two equal-sign nodes i, j has cosine +-1 and
    c(j, k) = -delta * c(i, j) * c(i, k), where delta = +-1 is the sign of i and j.
    """
    if g.n != 3 or not g.is_mixed():
        raise ValueError("rank3_is_degenerate needs a rank-3 mixed-sign graph.")
    for i, j, k in permutations(range(3)):
        s = g.signs
        if s[i] == s[j] != s[k]:
            cij = g.cosine(i, j)
            unit = sp.simplify(cij**2 - 1) == 0
            rel = sp.simplify(g.cosine(j, k) + s[i] * cij * g.cosine(i, k)) == 0
            return bool(unit and rel)
    raise AssertionError("unreachable: a mixed rank-3 sign pattern has an equal-sign pair")


def rank3_mixed_signature(g: CosineCoxeterGraph) -> Signature:
    """Lean ``rank3_mixed_signature`` / ``rank3_mixed_signature_degenerate``.

    (#plus, #minus, 0) off the degenerate locus, (1, 1, 1) on it.
    """
    if rank3_is_degenerate(g):
        return Signature(1, 1, 1)
    return Signature(g.signs.count(1), g.signs.count(-1), 0)


def path3_cosine_signature(c1: object, c2: object) -> Signature:
    """Lean ``allPlusPath_signature_of_lt`` / ``_of_eq`` / ``_of_gt``.

    The all-plus rank-3 path 0 - 1 - 2 with edge cosines c1, c2 in [-1, 1] has
    det B = 8 (1 - c1^2 - c2^2): signature (3, 0, 0) inside the circle c1^2 + c2^2 = 1
    (positive definite), (2, 0, 1) on it and (2, 1, 0) outside it. Exact for sympy inputs.
    """
    g = CosineCoxeterGraph([1, 1, 1], {(0, 1): c1, (1, 2): c2})
    s = sp.simplify(g.cosine(0, 1) ** 2 + g.cosine(1, 2) ** 2 - 1)
    if s == 0:
        return Signature(2, 0, 1)
    return Signature(3, 0, 0) if bool(s < 0) else Signature(2, 1, 0)


def path3_label_map(m1: ArrayLike, m2: ArrayLike) -> np.ndarray:
    """Classify the all-positive rank-3 path with real labels m1, m2 (issue #47).

    The labels enter only through c_k = cos(pi / m_k), so any real m != 0 makes sense.
    B = [[2, -2 c1, 0], [-2 c1, 2, -2 c2], [0, -2 c2, 2]] has leading minors 2,
    4 (1 - c1^2) and det B = 8 (1 - c1^2 - c2^2), so B is positive definite exactly
    when c1^2 + c2^2 < 1 (then c1^2 < 1 too). Works elementwise on NumPy arrays.

    Returns an integer array: 1 = positive definite, 0 = degenerate
    (c1^2 + c2^2 = 1 up to 1e-12), -1 = indefinite, -2 = undefined (m = 0).
    """
    m1 = np.asarray(m1, dtype=float)
    m2 = np.asarray(m2, dtype=float)
    bad = (np.abs(m1) < 1e-12) | (np.abs(m2) < 1e-12)
    with np.errstate(divide="ignore", invalid="ignore"):
        s = np.cos(np.pi / np.where(bad, 1.0, m1)) ** 2 + np.cos(np.pi / np.where(bad, 1.0, m2)) ** 2
    out = np.where(s < 1 - 1e-12, 1, np.where(s <= 1 + 1e-12, 0, -1))
    result: np.ndarray = np.where(bad, -2, out)
    return result
