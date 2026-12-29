"""Signed Dehn-twist products attached to an ordered mixed-sign Coxeter graph.

The matrix layer works for every reflection system (any real edge cosine). Write
``B = U + U^T`` with ``U`` upper triangular (Howlett's matrix, Theorem 1.1). The same ``U``
has a skew part ``J = U^T - U``, and each generator has two companions:

* the reflection ``s_i = I - e_i b_i / u_ii`` (``b_i`` is row ``i`` of ``B``),
* the twist ``t_i = I + e_i j_i / u_ii`` (``j_i`` is row ``i`` of ``J``).

In index order the products are ``s_0 ... s_{n-1} = -U^{-1} U^T`` and
``t_0 ... t_{n-1} = U^{-1} U^T``, so they differ by the sign ``-1``.

The surface layer needs a simply-laced graph (every edge labelled 3) and a ribbon structure:
a cyclic order of the edges at each node. Node ``v`` becomes an annulus with core curve
``g_v``, each edge becomes one square where two annuli cross, and ``i(g_v, g_w) = +1`` for
``v < w``. A node of sign ``+`` contributes a right twist and a node of sign ``-`` a left
twist. This is the construction of E. Hironaka, "Mapping classes associated to mixed-sign
Coxeter graphs" (arXiv:1110.1013).

Only ``is_hyperbolic_bundle`` and ``mapping_torus`` need SnapPy (``pip install snappy``).
"""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from itertools import permutations, product
from typing import Any

import sympy as sp

from .mixed_sign import MixedSignCoxeterGraph
from .reflection_system import ReflectionSystem

Ribbon = tuple[tuple[int, ...], ...]


def intersection_form(system: ReflectionSystem) -> sp.Matrix:
    """The skew form ``J = U^T - U``, where ``B = U + U^T`` and ``U`` is upper triangular."""
    U = system.howlett_U()
    return U.T - U


def twist_matrix(system: ReflectionSystem, i: int) -> sp.Matrix:
    """The signed twist ``t_i = I + e_i j_i / u_ii`` with ``u_ii = B_ii / 2``.

    For a mixed-sign graph ``u_ii`` is the sign of node ``i``, so a minus node gives the
    inverse of the twist that the plus node would give.
    """
    U = system.howlett_U()
    T = sp.eye(system.n)
    T[i, :] = T[i, :] + (U.T - U)[i, :] / U[i, i]
    return T


def twist_product(system: ReflectionSystem) -> sp.Matrix:
    """The product ``t_0 t_1 ... t_{n-1}``, multiplied out one factor at a time."""
    M = sp.eye(system.n)
    for i in range(system.n):
        M = M * twist_matrix(system, i)
    return sp.simplify(M)


def ribbon_structures(graph: MixedSignCoxeterGraph) -> Iterator[Ribbon]:
    """Every ribbon structure of a graph: all cyclic orders of the edges at every node.

    Edges are numbered by their position in ``sorted(graph.edges)``.
    """
    edges = sorted(graph.edges)
    options = []
    for v in range(graph.n):
        at_v = [k for k, e in enumerate(edges) if v in e]
        options.append([tuple(at_v[:1]) + p for p in permutations(at_v[1:])])
    yield from product(*options)


@dataclass(frozen=True)
class _Segment:
    """A piece of the core curve of ``node``, from square ``start`` to square ``end``."""

    start: int
    end: int
    node: int


class TwistSurface:
    """The surface of annuli of an ordered signed graph, with its product of twists.

    ``ribbon[v]`` lists the edges at node ``v`` in cyclic order (default: increasing).
    The mapping class is ``phi = T_0^{s_0} T_1^{s_1} ... T_{n-1}^{s_{n-1}}``, a composition of
    functions, so the last twist acts first.
    """

    def __init__(self, graph: MixedSignCoxeterGraph, ribbon: Sequence[Sequence[int]] | None = None):
        if any(m != 3 for m in graph.edges.values()):
            raise ValueError("the surface is defined for simply-laced graphs (every edge labelled 3)")
        if not graph.is_irreducible() or graph.n < 2:
            raise ValueError("the graph must be connected with at least two nodes")
        self.graph = graph
        self.edges: list[tuple[int, int]] = sorted(graph.edges)
        at = [sorted(k for k, e in enumerate(self.edges) if v in e) for v in range(graph.n)]
        self.ribbon: Ribbon = tuple(tuple(r) for r in (at if ribbon is None else ribbon))
        if [sorted(r) for r in self.ribbon] != at:
            raise ValueError("ribbon[v] must list each edge at node v exactly once")
        self._segments = [_Segment(k, r[(a + 1) % len(r)], v)
                          for v, r in enumerate(self.ribbon) for a, k in enumerate(r)]
        self._leaving = {(s.start, s.node): i for i, s in enumerate(self._segments)}
        self._arriving = {(s.end, s.node): i for i, s in enumerate(self._segments)}

    # -- topology ---------------------------------------------------------------------

    @property
    def euler_characteristic(self) -> int:
        """Annuli have Euler characteristic 0 and each crossing square removes 1."""
        return -len(self.edges)

    @property
    def boundary_components(self) -> int:
        """Trace the boundary by gluing the corners of the squares along the segments."""
        # On square k = (a, b) with a < b, curve a runs west to east and b south to north.
        parent = {(k, c): (k, c) for k in range(len(self.edges)) for c in ("NE", "NW", "SE", "SW")}

        def find(x: tuple[int, str]) -> tuple[int, str]:
            while parent[x] != x:
                x = parent[x]
            return x

        for s in self._segments:
            east = self.edges[s.start][0] == s.node
            left_out, right_out = ("NE", "SE") if east else ("NW", "NE")
            east = self.edges[s.end][0] == s.node
            left_in, right_in = ("NW", "SW") if east else ("SW", "SE")
            parent[find((s.start, left_out))] = find((s.end, left_in))
            parent[find((s.start, right_out))] = find((s.end, right_in))
        return len({find(x) for x in parent})

    @property
    def genus(self) -> int:
        return (2 - self.boundary_components - self.euler_characteristic) // 2

    # -- action on homology -----------------------------------------------------------

    def _crossings(self, v: int) -> list[tuple[int, int]]:
        """Segments that cross a copy of curve ``v`` pushed to its left, with ``i(g_v, segment)``."""
        out = []
        for k in self.ribbon[v]:
            a, b = self.edges[k]
            out.append((self._leaving[k, b], 1) if a == v else (self._arriving[k, a], -1))
        return out

    def homology_action(self) -> sp.Matrix:
        """Matrix of ``phi`` on ``H_1(S; Z)``, of rank ``|E| + 1``, from Picard-Lefschetz.

        Computed from the surface itself, not from ``U``. The curves ``g_v`` span a subspace of
        rank ``n``, which is everything only when the graph is a tree.
        """
        m = len(self._segments)
        M = sp.eye(m)
        for v, sign in enumerate(self.graph.signs):
            curve = sp.Matrix([int(s.node == v) for s in self._segments])
            row = sp.zeros(1, m)
            for i, crossing in self._crossings(v):
                row[i] += crossing
            M = M * (sp.eye(m) + sign * curve * row)
        boundary = sp.zeros(len(self.edges), m)
        for i, s in enumerate(self._segments):
            boundary[s.start, i] -= 1
            boundary[s.end, i] += 1
        # A cycle is determined by its coefficients off a spanning tree.
        free = self._off_spanning_tree()
        K = sp.Matrix.hstack(*boundary.nullspace())
        cycles = K * K.extract(free, list(range(K.cols))).inv()
        return (M * cycles).extract(free, list(range(len(free))))

    def _off_spanning_tree(self) -> list[int]:
        root = list(range(len(self.edges)))
        free = []
        for i, s in enumerate(self._segments):
            a, b = root[s.start], root[s.end]
            if a == b:
                free.append(i)
            else:
                root = [b if r == a else r for r in root]
        return free

    # -- the geometric stretch factor ----------------------------------------------------

    def stretch_estimate(self, max_length: int = 100_000, max_steps: int = 60) -> float | None:
        """Estimate the stretch factor from the growth of a curve under iteration of ``phi``.

        A closed curve is a cyclic word in the segments, and a twist inserts copies of its core
        curve wherever the word crosses it. For a pseudo-Anosov class the reduced length grows
        like ``lambda^k``. This is a numerical estimate, not a proof, and returns ``None`` if the
        length does not reach ``max_length`` in ``max_steps`` steps.
        """
        maps = []
        for v, sign in enumerate(self.graph.signs):
            image = {i + 1: [i + 1] for i in range(len(self._segments))}
            for (seg, crossing), k in zip(self._crossings(v), self.ribbon[v]):
                loop = self._loop(v, k)
                if sign * crossing < 0:
                    loop = [-x for x in reversed(loop)]
                image[seg + 1] = loop + [seg + 1] if crossing > 0 else [seg + 1] + loop
            maps.append(image)
        word = self._loop(0, self.ribbon[0][0])
        lengths = [len(word)]
        while lengths[-1] < max_length and len(lengths) <= max_steps:
            for image in reversed(maps):
                word = _substitute(image, word)
            lengths.append(len(word))
        return None if lengths[-1] < max_length else lengths[-1] / lengths[-2]

    def _loop(self, v: int, k: int) -> list[int]:
        """Curve ``v`` as a loop of segments based at square ``k`` (numbered from 1)."""
        r = self.ribbon[v]
        a = r.index(k)
        return [self._leaving[x, v] + 1 for x in r[a:] + r[:a]]

    # -- three-manifolds (SnapPy) ------------------------------------------------------------

    def twister_file(self) -> str:
        """The surface as a Twister surface file, with every boundary component a puncture.

        Twister treats a complementary region as a puncture only if an arc ends in it, so an
        arc crosses every segment. The arcs are not used in the monodromy.
        """
        lines = ["# A Twister surface file"]
        square = len(self.edges)
        arcs = []
        for v, r in enumerate(self.ribbon):
            marks = []
            for k in r:
                marks += [f"{'+' if self.edges[k][0] == v else '-'}{k}", f"+{square}"]
                arcs.append(square)
                square += 1
            lines.append(f"annulus,a{v}_,A{v}_,{','.join(marks)}#")
        lines += [f"rectangle,x{s}_,X{s}_,-{s}#" for s in arcs]
        return "\n".join(lines) + "\n"

    def monodromy_word(self, power: int = 1) -> str:
        """``phi^power`` as a Twister word. Twister reads left to right, so node n-1 comes first."""
        letters = [f"{'a' if s > 0 else 'A'}{v}_" for v, s in enumerate(self.graph.signs)]
        return "*".join(letters[::-1] * power)

    def mapping_torus(self, power: int = 1) -> Any:
        """The mapping torus of ``phi^power`` as a SnapPy manifold."""
        from snappy import twister

        return twister.Surface(self.twister_file()).bundle(self.monodromy_word(power), warnings=False)


def _substitute(image: dict[int, list[int]], word: list[int]) -> list[int]:
    """Apply a substitution to a cyclic word and reduce it cyclically."""
    out: list[int] = []
    for x in word:
        for y in image[x] if x > 0 else [-t for t in reversed(image[-x])]:
            if out and out[-1] == -y:
                out.pop()
            else:
                out.append(y)
    i = 0
    while len(out) - 2 * i > 1 and out[i] == -out[-1 - i]:
        i += 1
    return out[i:len(out) - i]


def is_hyperbolic_bundle(surface: TwistSurface, tries: int = 25) -> bool:
    """True if SnapPy finds a positively oriented geometric triangulation of the mapping torus.

    By Thurston's theorem the mapping torus is hyperbolic exactly when ``phi`` is pseudo-Anosov.
    ``True`` is strong numerical evidence (double precision, not interval arithmetic).
    ``False`` only says that no such triangulation was found in ``tries`` attempts.
    """
    M = surface.mapping_torus()
    for _ in range(tries):
        if M.solution_type() == "all tetrahedra positively oriented":
            return True
        M.randomize()
    return False
