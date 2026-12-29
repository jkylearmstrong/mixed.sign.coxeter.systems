"""Which signed trees give a hyperbolic link? The case analysis of Futer and Gueritaud, exactly.

A signed tree gives a surface plumbed from Hopf bands, one per node, and its boundary is an
arborescent link. Theorem 1.5 of D. Futer and F. Gueritaud, "Angled decompositions of
arborescent link complements" (arXiv:math/0610775, after Bonahon and Siebenmann) lists the
prime arborescent links that are not hyperbolic, and section 3 gives an algorithm that finds
them. For a signed tree the algorithm only needs the continued fractions of the chains, with
entries +2 and -2, so it runs in exact arithmetic here. See notebooks/03-signed-trees.qmd.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from .mixed_sign import MixedSignCoxeterGraph


def chain_fraction(signs: Sequence[int]) -> Fraction:
    """The continued fraction ``2 s_1 - 1/(2 s_2 - 1/(... - 1/(2 s_k)))`` of a chain of signs."""
    if not signs:
        raise ValueError("a chain needs at least one node")
    x = Fraction(2 * signs[-1])
    for s in reversed(signs[:-1]):
        x = 2 * s - 1 / x
    return x


def exceptional_family(tree: MixedSignCoxeterGraph) -> str | None:
    """The non-hyperbolic family of the link of a signed tree: "I", "II", "III", or None.

    I: the boundary of one unknotted band. II: two parallel components, each bounding a disk
    that the link meets twice. III: the pretzel link P(p, q, r, -1) with 1/p + 1/q + 1/r >= 1,
    or its mirror image. None means that the link is hyperbolic.
    """
    if not tree.is_tree() or tree.n < 2 or any(m != 3 for m in tree.edges.values()):
        raise ValueError("expected a simply-laced tree with at least two nodes")
    adjacent = tree.adjacency_list()
    branch = [v for v in range(tree.n) if len(adjacent[v]) >= 3]

    def walk(start: int, step: int) -> tuple[list[int], int | None]:
        """Signs along the chain from ``start`` through ``step``, and the branch node it reaches."""
        chain, before, here = [], start, step
        while len(adjacent[here]) == 2:
            chain.append(tree.signs[here])
            before, here = here, next(w for w in adjacent[here] if w != before)
        if len(adjacent[here]) == 1:
            return [*chain, tree.signs[here]], None
        return chain, here

    if not branch:
        end = next(v for v in range(tree.n) if len(adjacent[v]) == 1)
        slope = 1 / chain_fraction([tree.signs[end], *walk(end, adjacent[end][0])[0]])
        near = any(abs(slope - m) == Fraction(1, slope.denominator) for m in (-1, 0, 1))
        return "I" if near else None

    arms = {v: [1 / chain_fraction(c) for c, stop in (walk(v, w) for w in adjacent[v]) if stop is None]
            for v in branch}
    if len(branch) == 1:
        return _one_branch_node(tree.signs[branch[0]], arms[branch[0]])

    # A branch node with two arms of slope +-1/2 and one more edge has a second fibration.
    # Its slope is an integer m; two such nodes merge when the chain between them allows it.
    half = Fraction(1, 2)
    ends = {v: 2 * tree.signs[v] - sum(arms[v], Fraction(0)) for v in branch
            if len(adjacent[v]) == 3 and len(arms[v]) == 2 and all(abs(f) == half for f in arms[v])}
    merged_into: dict[int, int] = {}
    for v, m in ends.items():
        chain, stop = next((c, u) for c, u in (walk(v, w) for w in adjacent[v]) if u is not None)
        assert stop is not None
        if m == (1 / chain_fraction(chain) if chain else 0):
            merged_into[stop] = merged_into.get(stop, 0) + 1
        if stop in ends:
            y = ends[stop]
            for s in reversed(chain):
                y = 2 * s - 1 / y
            if m * y == 1:
                return "II"
    return "II" if any(count >= 2 for count in merged_into.values()) else None


def _one_branch_node(sign: int, slopes: list[Fraction]) -> str | None:
    """A Montesinos link: one branch node with its arms (cases 3 and 4 of the algorithm)."""
    twist = 2 * sign - sum(slopes, Fraction(0))
    if len(slopes) == 4:
        return "II" if twist == 0 and all(abs(f) == Fraction(1, 2) for f in slopes) else None
    if len(slopes) == 3:
        for mirror in (1, -1):
            inverse = [Fraction(1, f.denominator) for f in slopes]
            if (all((mirror * f + q).denominator == 1 for f, q in zip(slopes, inverse))
                    and mirror * twist == sum(inverse) - 1 >= 0):
                return "III"
    return None


def trees(n: int) -> list[tuple[tuple[int, int], ...]]:
    """One edge list for every tree with ``n`` nodes, up to isomorphism (brute force, small n)."""
    if n == 1:
        return [()]
    found: dict[str, tuple[tuple[int, int], ...]] = {}
    for edges in trees(n - 1):
        for v in range(n - 1):
            grown = (*edges, (v, n - 1))
            found.setdefault(_canonical(n, grown), grown)
    return list(found.values())


def _canonical(n: int, edges: Sequence[tuple[int, int]]) -> str:
    near: list[list[int]] = [[] for _ in range(n)]
    for a, b in edges:
        near[a].append(b)
        near[b].append(a)

    def code(v: int, parent: int) -> str:
        return "(" + "".join(sorted(code(w, v) for w in near[v] if w != parent)) + ")"

    return min(code(v, -1) for v in range(n))
