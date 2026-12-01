"""Sign-block rigidity, rank-4 paths, rank-4/5 cycles, node and edge addition (SignBlocks.lean)."""

from __future__ import annotations

import itertools

import numpy as np
import pytest
import sympy as sp

from mixed_sign_coxeter import (
    CosineCoxeterGraph,
    cycle_graph,
    cycle_is_rigid,
    edge_addition,
    is_same_sign_dominant,
    node_addition,
    path_graph,
    path_is_rigid,
    path_negative_range,
    path_pivots,
    sign_block_signature,
    sign_runs,
)

R = sp.Rational
RNG = np.random.default_rng(20261130)


def _float_B(signs, edges):
    n = len(signs)
    B = np.diag(2.0 * np.array(signs, dtype=float))
    for (i, j), c in edges.items():
        B[i, j] = B[j, i] = -2.0 * c
    return B


def _sig(B, tol=1e-9):
    e = np.linalg.eigvalsh(B)
    return int((e > tol).sum()), int((e < -tol).sum()), int((abs(e) <= tol).sum())


def _path_edges(cs):
    return {(k, k + 1): c for k, c in enumerate(cs)}


def _cycle_edges(cs):
    n = len(cs)
    return {(k, (k + 1) % n): c for k, c in enumerate(cs)}


# ---------------------------------------------------------------- sign-block rigidity


def test_sign_runs():
    assert sign_runs([1, 1, -1, 1]) == [(1, 2), (-1, 1), (1, 1)]
    assert sign_runs([1, 1, -1, 1], cyclic=True) == [(-1, 1), (1, 3)]
    assert sign_runs([1, 1, 1], cyclic=True) == [(1, 3)]


def test_dominant_graphs_have_sign_count_signature():
    """Random graphs whose same-sign subgraph is a matching: (#plus, #minus, 0) when det != 0."""
    for _ in range(300):
        n = int(RNG.integers(2, 8))
        signs = list(RNG.choice([1, -1], size=n))
        edges = {}
        used = set()
        for i, j in itertools.combinations(range(n), 2):
            if RNG.random() < 0.5:
                if signs[i] == signs[j]:
                    if i in used or j in used:
                        continue
                    used |= {i, j}
                edges[(i, j)] = RNG.uniform(-1, 1)
        p, q, z = _sig(_float_B(signs, edges))
        assert p <= signs.count(1) and q <= signs.count(-1)
        if z == 0:
            assert (p, q) == (signs.count(1), signs.count(-1))


def test_diagonal_dominance_beyond_matchings():
    """A + triangle with cosines 1/2 on two edges at a node: sums 1, 1/2, 1/2 <= 1."""
    g = CosineCoxeterGraph([1, 1, 1, -1], {(0, 1): R(1, 2), (0, 2): R(1, 2), (2, 3): R(9, 10)})
    assert is_same_sign_dominant(g)
    assert sign_block_signature(g).as_tuple() == g.signature().as_tuple() == (3, 1, 0)


def test_path_run_rule_and_range():
    """Paths up to rank 7: rigid iff runs <= 2, and every signature lies in the run range."""
    for n in range(2, 8):
        for signs in itertools.product([1, -1], repeat=n):
            lo, hi = path_negative_range(signs)
            seen = set()
            for _ in range(400):
                cs = RNG.uniform(-1, 1, n - 1)
                p, q, z = _sig(_float_B(signs, _path_edges(cs)))
                if z == 0:
                    seen.add(q)
            assert seen <= set(range(lo, hi + 1)), (signs, seen, lo, hi)
            if path_is_rigid(signs):
                assert lo == hi == signs.count(-1)
                assert seen == {lo}


def test_path_range_is_attained():
    """Cut the path into runs, push triples of each run past the disk: every q in range."""
    for n in range(2, 9):
        for signs in itertools.product([1, -1], repeat=n):
            runs = sign_runs(signs)
            lo, hi = path_negative_range(signs)
            got = set()
            for choice in itertools.product(range(3), repeat=len(runs)):
                cs = []
                for k, (_, length) in enumerate(runs):
                    cs += [0.999 if i < 3 * choice[k] and i % 3 != 2 else 0.0
                           for i in range(length - 1)]
                    if k < len(runs) - 1:
                        cs.append(0.0)
                got.add(_sig(_float_B(signs, _path_edges(cs)))[1])
            assert set(range(lo, hi + 1)) <= got


def test_all_plus_path_ceiling():
    """Lean path_allPlus_negEigenCount_le: q <= floor(n / 3), attained."""
    for n in range(1, 13):
        worst = 0
        for _ in range(500):
            cs = RNG.uniform(-1, 1, n - 1)
            worst = max(worst, _sig(_float_B([1] * n, _path_edges(cs)))[1])
        assert worst <= n // 3
        assert path_negative_range([1] * n) == (0, n // 3)


def test_cycle_run_rule():
    """Cycles up to rank 7: rigid iff every cyclic run has length <= 2."""
    for n in range(3, 8):
        for signs in itertools.product([1, -1], repeat=n):
            if signs[0] == -1:
                continue
            seen = set()
            for _ in range(600):
                cs = RNG.uniform(-1, 1, n)
                p, q, z = _sig(_float_B(signs, _cycle_edges(cs)))
                if z == 0:
                    seen.add((p, q))
            if cycle_is_rigid(signs):
                assert seen == {(signs.count(1), signs.count(-1))}, signs
            else:
                assert len(seen) >= 2, signs


def test_cycle_is_path_plus_at_most_one():
    """Deleting a node: q(cycle) - q(path) is 0 or 1, and 1 exactly when the dets differ in sign."""
    for n in range(3, 8):
        for _ in range(300):
            signs = list(RNG.choice([1, -1], size=n))
            cs = RNG.uniform(-1, 1, n)
            C = _float_B(signs, _cycle_edges(cs))
            v = int(RNG.integers(n))
            keep = [i for i in range(n) if i != v]
            P = C[np.ix_(keep, keep)]
            dC, dP = np.linalg.det(C), np.linalg.det(P)
            if min(abs(dC), abs(dP)) < 1e-6:
                continue
            jump = _sig(C)[1] - _sig(P)[1]
            assert jump in (0, 1)
            assert (jump == 1) == (dC * dP < 0)


def test_all_plus_cycle_bound():
    """q(all-plus C_n) <= floor((n - 1) / 3) + 1 by interlacing with the path; 3 at n = 7."""
    for n in range(3, 11):
        worst = 0
        for _ in range(800):
            cs = RNG.uniform(-1, 1, n)
            worst = max(worst, _sig(_float_B([1] * n, _cycle_edges(cs)))[1])
        assert worst <= (n - 1) // 3 + 1
    w7 = [R(x) for x in ["0.988", "-0.673", "0.969", "0.641", "-0.994", "-0.859", "-0.856"]]
    assert cycle_graph([1] * 7, w7).signature().as_tuple() == (4, 3, 0)


# ---------------------------------------------------------------- rank 4


C1, C2, C3, C4, C5 = sp.symbols("c1:6")


def test_path4_determinants():
    d = sp.symbols("d0:4")
    B = sp.Matrix(4, 4, lambda i, j: 2 * d[i] if i == j else (-2 * [C1, C2, C3][min(i, j)]
                                                             if abs(i - j) == 1 else 0))
    expected = 16 * (d[0] * d[1] * d[2] * d[3] - d[2] * d[3] * C1**2 - d[0] * d[3] * C2**2
                     - d[0] * d[1] * C3**2 + C1**2 * C3**2)
    assert sp.expand(B.det() - expected) == 0
    table = {
        (1, 1, 1, 1): (1 - C1**2) * (1 - C3**2) - C2**2,
        (1, 1, 1, -1): C2**2 - (1 - C1**2) * (1 + C3**2),
        (1, 1, -1, 1): -(1 - C1**2) * (1 + C3**2) - C2**2,
        (1, 1, -1, -1): (1 - C1**2) * (1 - C3**2) + C2**2,
        (1, -1, 1, -1): (1 + C1**2) * (1 + C3**2) + C2**2,
        (1, -1, -1, 1): (1 + C1**2) * (1 + C3**2) - C2**2,
    }
    for signs, det16 in table.items():
        Bs = B.subs(dict(zip(d, signs)))
        assert sp.expand(Bs.det() / 16 - det16) == 0


@pytest.mark.parametrize("signs,cs,expected", [
    ((1, 1, 1, 1), (R(1, 10),) * 3, (4, 0, 0)),
    ((1, 1, 1, 1), (R(1, 10), R(9, 10), R(9, 10)), (3, 1, 0)),
    ((1, 1, 1, -1), (R(1, 10),) * 3, (3, 1, 0)),
    ((1, 1, 1, -1), (R(9, 10), R(9, 10), R(1, 10)), (2, 2, 0)),
    ((1, 1, -1, 1), (R(1, 2),) * 3, (3, 1, 0)),
    ((1, 1, -1, -1), (R(1, 2),) * 3, (2, 2, 0)),
    ((1, -1, 1, -1), (R(1, 2),) * 3, (2, 2, 0)),
    ((1, -1, -1, 1), (R(1, 2),) * 3, (2, 2, 0)),
    # degenerate sets
    ((1, 1, 1, 1), (1, 0, 1), (2, 0, 2)),
    ((1, 1, -1, 1), (1, 0, R(1, 2)), (2, 1, 1)),
    ((1, 1, -1, -1), (1, 0, 1), (1, 1, 2)),
    ((1, -1, -1, 1), (0, 1, 0), (2, 1, 1)),
])
def test_path4_witnesses(signs, cs, expected):
    assert path_graph(signs, cs).signature().as_tuple() == expected


def test_path4_pivot_automaton():
    """Number of negative pivots = number of negative eigenvalues; magnitude lemma bounds."""
    for signs in itertools.product([1, -1], repeat=4):
        for _ in range(60):
            cs = [R(int(x), 20) for x in RNG.integers(-19, 20, 3)]
            piv = path_pivots(signs, cs)
            if any(p in (0, sp.zoo) for p in piv):
                continue
            assert sum(1 for p in piv if p < 0) == path_graph(signs, cs).signature().negative
    for _ in range(200):
        cs = [R(int(x), 20) for x in RNG.integers(-20, 21, 3)]
        p = path_pivots((1, 1, -1, -1), cs)
        if p[2] != sp.zoo:
            assert abs(p[2]) >= 1
        p = path_pivots((1, -1, -1, 1), cs)
        assert abs(p[1]) >= 1


def test_cycle4_determinants_and_witnesses():
    d = sp.symbols("d0:4")
    cs = [C1, C2, C3, C4]
    B = sp.zeros(4)
    for i in range(4):
        B[i, i] = 2 * d[i]
        B[i, (i + 1) % 4] = B[(i + 1) % 4, i] = -2 * cs[i]
    expected = 16 * (d[0] * d[1] * d[2] * d[3] - d[2] * d[3] * C1**2 - d[0] * d[3] * C2**2
                     - d[0] * d[1] * C3**2 - d[1] * d[2] * C4**2 + C1**2 * C3**2
                     + C2**2 * C4**2 - 2 * C1 * C2 * C3 * C4)
    assert sp.expand(B.det() - expected) == 0
    alt = B.subs(dict(zip(d, (1, -1, 1, -1)))).det() / 16
    assert sp.expand(alt - (1 + C1**2 + C2**2 + C3**2 + C4**2 + (C1 * C3 - C2 * C4) ** 2)) == 0
    for cs_, sig in [((R(1, 10),) * 4, (4, 0, 0)),
                     ((R(9, 10), R(9, 10), R(1, 10), R(1, 10)), (3, 1, 0)),
                     ((1, 1, 1, -1), (2, 2, 0))]:
        assert cycle_graph([1, 1, 1, 1], cs_).signature().as_tuple() == sig


def test_cycle5_witnesses():
    p1 = cycle_graph([-1, -1, 1, 1, 1], [R(1, 10)] * 5)
    p2 = cycle_graph([-1, -1, 1, 1, 1], [R(1, 10), R(1, 10), R(9, 10), R(9, 10), R(1, 10)])
    assert p1.B.det() == R(99008, 3125) and p2.B.det() == R(-61152, 3125)
    assert p1.signature().as_tuple() == (3, 2, 0)
    assert p2.signature().as_tuple() == (2, 3, 0)
    # the witness from the cycles note
    w = [R(x) for x in ["0.274", "-0.46", "-0.918", "-0.967", "0.627"]]
    assert cycle_graph([-1, -1, 1, 1, 1], w).signature().as_tuple() == (2, 3, 0)
    # its determinant is irreducible over Q (a genuine quintic boundary)
    cs = [C1, C2, C3, C4, C5]
    sg = [-1, -1, 1, 1, 1]
    B = sp.zeros(5)
    for i in range(5):
        B[i, i] = 2 * sg[i]
        B[i, (i + 1) % 5] = B[(i + 1) % 5, i] = -2 * cs[i]
    det = B.det()
    _, factors = sp.factor_list(sp.expand(det))
    assert len(factors) == 1 and factors[0][1] == 1


# ---------------------------------------------------------------- node and edge addition


def test_node_addition_matches_direct():
    for _ in range(60):
        n = int(RNG.integers(1, 5))
        signs = list(RNG.choice([1, -1], size=n))
        edges = {(i, j): R(int(RNG.integers(-9, 10)), 10)
                 for i, j in itertools.combinations(range(n), 2) if RNG.random() < 0.5}
        g = CosineCoxeterGraph(signs, edges)
        if g.B.det() == 0:
            continue
        cs = [R(int(x), 10) for x in RNG.integers(-9, 10, n)]
        delta = int(RNG.choice([1, -1]))
        B_new, schur, det_new, sig = node_addition(g.B, delta, cs)
        assert B_new.det() == det_new
        if det_new != 0:
            assert sig.as_tuple() == CosineCoxeterGraph(
                signs + [delta],
                {**edges, **{(i, n): c for i, c in enumerate(cs) if c != 0}}).signature().as_tuple()


def test_node_addition_worked_example():
    B = path_graph([1, 1], [R(1, 2)]).B
    _, schur, det_new, sig = node_addition(B, -1, [R(3, 10), R(7, 10)])
    assert schur == R(-308, 75) and det_new == R(-308, 25)
    assert sig.as_tuple() == (2, 1, 0)
    tri = cycle_graph([1, 1, -1], [R(1, 2), R(7, 10), R(3, 10)])
    assert tri.B.det() == det_new


def test_edge_addition_can_remove_a_negative_eigenvalue():
    """Closing (+,+,+) with c = (4/5, 4/5) by an edge of cosine -4/5: (2,1,0) -> (3,0,0)."""
    P = path_graph([1, 1, 1], [R(4, 5), R(4, 5)])
    assert P.signature().as_tuple() == (2, 1, 0)
    B_new, det_new, sig = edge_addition(P.B, 0, 2, R(-4, 5))
    T = cycle_graph([1, 1, 1], [R(4, 5), R(4, 5), R(-4, 5)])
    assert B_new == T.B and det_new == T.B.det()
    assert sig.as_tuple() == T.signature().as_tuple() == (3, 0, 0)


def test_edge_addition_random():
    for _ in range(80):
        n = int(RNG.integers(2, 6))
        signs = list(RNG.choice([1, -1], size=n))
        edges = {(k, k + 1): R(int(RNG.integers(-9, 10)), 10) for k in range(n - 1)}
        g = CosineCoxeterGraph(signs, edges)
        if g.B.det() == 0 or n < 3:
            continue
        c = R(int(RNG.choice([x for x in range(-9, 10) if x != 0])), 10)
        B_new, det_new, sig = edge_addition(g.B, 0, n - 1, c)
        assert B_new.det() == det_new
        if det_new != 0:
            h = CosineCoxeterGraph(signs, {**edges, (0, n - 1): c})
            assert sig.as_tuple() == h.signature().as_tuple()
