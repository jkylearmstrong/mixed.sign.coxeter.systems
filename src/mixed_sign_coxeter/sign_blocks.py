"""Sign blocks: when the node signs alone fix the signature (``SignBlocks.lean``).

For a cosine graph (signs +-1 on the nodes, cosines c in [-1, 1] on the edges) the form
B = 2 diag(sign) - 2 C is positive semidefinite on any set T of + nodes whose same-sign
cosine sums satisfy sum |c(i, j)| <= 1 (weak diagonal dominance), so the number of
negative eigenvalues is at most n - |T|. Applied to all + nodes and all - nodes this is
**sign-block rigidity**: the signature is (#plus, #minus, 0) whenever det B != 0.

On a path or a cycle the condition says every maximal run of equal signs (cyclically, for
a cycle) has length at most 2, and that is also necessary: a run of 3 contains an all-plus
(or all-minus) rank-3 path that leaves the disk c1^2 + c2^2 < 1 and turns one more
eigenvalue. For paths the full range of signatures is given by ``path_negative_range``.

Also here: the leading-minor pivots of a path (the "automaton" of the rank-4 induction
notes) and the node- and edge-addition update rules (Schur complement and Haynsworth
inertia additivity).
"""

from __future__ import annotations

from collections.abc import Sequence

import numpy as np
import sympy as sp

from .cosine_graph import CosineCoxeterGraph, _as_expr
from .mixed_sign import SignLike, _parse_sign
from .reflection_system import Signature


def _tidy(value: object) -> sp.Expr:
    """Simplify without leaving the exact value.

    Not ``sp.nsimplify``: that searches for a nearby closed form even when given an exact
    rational, and turns 3473/125 into a product of 23rd roots.
    """
    expr = sp.sympify(value)
    return expr if expr.is_Rational else sp.simplify(expr)


def path_graph(signs: Sequence[SignLike], cosines: Sequence[object]) -> CosineCoxeterGraph:
    """The path 0 - 1 - ... - (n-1), cosine ``cosines[k]`` on edge k - (k+1) (Lean ``path``)."""
    n = len(signs)
    if len(cosines) != n - 1:
        raise ValueError(f"A path on {n} nodes has {n - 1} edges, got {len(cosines)} cosines.")
    return CosineCoxeterGraph(signs, {(k, k + 1): c for k, c in enumerate(cosines)})


def cycle_graph(signs: Sequence[SignLike], cosines: Sequence[object]) -> CosineCoxeterGraph:
    """The cycle 0 - 1 - ... - (n-1) - 0, cosine ``cosines[k]`` on edge k - (k+1 mod n).

    Matches Lean ``cycle4`` / ``cycle5`` (the last cosine is on the closing edge).
    """
    n = len(signs)
    if n < 3 or len(cosines) != n:
        raise ValueError("A cycle needs n >= 3 nodes and n cosines.")
    return CosineCoxeterGraph(signs, {(k, (k + 1) % n): c for k, c in enumerate(cosines)})


def sign_runs(signs: Sequence[SignLike], cyclic: bool = False) -> list[tuple[int, int]]:
    """Maximal runs of equal signs as ``(sign, length)``; cyclic runs wrap around."""
    s = [_parse_sign(x) for x in signs]
    if not s:
        return []
    if cyclic:
        if len(set(s)) == 1:
            return [(s[0], len(s))]
        k = next(i for i in range(len(s)) if s[i] != s[i - 1])
        s = s[k:] + s[:k]
    runs: list[list[int]] = []
    for x in s:
        if runs and runs[-1][0] == x:
            runs[-1][1] += 1
        else:
            runs.append([x, 1])
    return [(a, b) for a, b in runs]


def is_same_sign_dominant(g: CosineCoxeterGraph) -> bool:
    """Lean ``SameSignDominant``: every node's same-sign cosines have sum |c| <= 1."""
    for i in range(g.n):
        total = sum(abs(g.cosine(i, j)) for j in range(g.n) if j != i and g.signs[j] == g.signs[i])
        if bool(_tidy(total - 1) > 0):
            return False
    return True


def sign_block_signature(g: CosineCoxeterGraph) -> Signature:
    """Lean ``signature_of_sameSignDominant``: (#plus, #minus, 0) for a dominant, nondegenerate g."""
    if not is_same_sign_dominant(g):
        raise ValueError("The graph is not same-sign dominant.")
    if sp.simplify(g.B.det()) == 0:
        raise ValueError("det B = 0: only the bounds p <= #plus, q <= #minus hold.")
    return Signature(g.signs.count(1), g.signs.count(-1), 0)


def path_is_rigid(signs: Sequence[SignLike]) -> bool:
    """A path sign pattern is rigid exactly when every run of equal signs has length <= 2."""
    return all(length <= 2 for _, length in sign_runs(signs))


def cycle_is_rigid(signs: Sequence[SignLike]) -> bool:
    """A cycle sign pattern is rigid exactly when every cyclic run has length <= 2.

    The all-plus and all-minus cycles (one run of length n >= 3) are not rigid.
    """
    return all(length <= 2 for _, length in sign_runs(signs, cyclic=True))


def path_negative_range(signs: Sequence[SignLike]) -> tuple[int, int]:
    """The range of q (negative eigenvalues) over nondegenerate cosine choices on a path.

    With m minus signs, q runs over every integer from
    m - sum over minus runs of floor(L / 3) to m + sum over plus runs of floor(L / 3).
    The upper bound is the Lean ``path_allPlus_negEigenCount_le`` argument run on each
    plus run (drop every third node); the extremes are reached by cutting the path into
    its runs (zero cosines between runs, nonzero after a small perturbation) and pushing
    triples of each run past the rank-3 disk.
    """
    m = sum(1 for x in signs if _parse_sign(x) == -1)
    runs = sign_runs(signs)
    lo = m - sum(length // 3 for s, length in runs if s == -1)
    hi = m + sum(length // 3 for s, length in runs if s == 1)
    return lo, hi


def path_pivots(signs: Sequence[SignLike], cosines: Sequence[object]) -> list[sp.Expr]:
    """Pivots p_k = d_k / d_{k-1} of a path, d_k = (leading k x k minor) / 2^k.

    d_0 = 1, d_1 = delta_0, d_k = delta_{k-1} d_{k-1} - c_{k-1}^2 d_{k-2}, so
    p_k = delta_{k-1} - c_{k-1}^2 / p_{k-1}. A zero pivot (degenerate leading minor)
    returns ``sp.zoo`` for the next one. When all leading minors are nonzero, the number
    of negative pivots is the number of negative eigenvalues (Sylvester).
    """
    s = [_parse_sign(x) for x in signs]
    c = [_as_expr(x) for x in cosines]
    d = [sp.Integer(1), sp.Integer(s[0])]
    for k in range(2, len(s) + 1):
        d.append(sp.expand(s[k - 1] * d[k - 1] - c[k - 2] ** 2 * d[k - 2]))
    return [sp.zoo if d[k - 1] == 0 else _tidy(d[k] / d[k - 1]) for k in range(1, len(s) + 1)]


def node_addition(
    B: sp.Matrix, sign: SignLike, cosines: Sequence[object]
) -> tuple[sp.Matrix, sp.Expr, sp.Expr, Signature]:
    """Add one node with sign ``sign`` and cosines ``cosines[i]`` to the old nodes.

    Returns ``(B_new, schur, det_new, signature_new)`` where schur = 2 delta - u^T B^-1 u
    (u = -2c) is the new pivot, det_new = det B * schur (Lean ``nodeAddition_det``) and,
    by Haynsworth inertia additivity, the new signature adds one to the count matching
    the sign of ``schur``. Needs det B != 0.
    """
    B = sp.Matrix(B)
    n = B.shape[0]
    delta = _parse_sign(sign)
    u = sp.Matrix([-2 * _as_expr(c) for c in cosines])
    if u.shape[0] != n:
        raise ValueError(f"Need {n} cosines, got {u.shape[0]}.")
    if B.det() == 0:
        raise ValueError("node_addition needs det B != 0.")
    schur = _tidy(2 * delta - (u.T * B.inv() * u)[0, 0])
    B_new = B.row_join(u).col_join(u.T.row_join(sp.Matrix([[2 * delta]])))
    e = np.linalg.eigvalsh(np.array(B.evalf(30), dtype=float))
    p, q, z = int((e > 1e-9).sum()), int((e < -1e-9).sum()), 0
    if schur > 0:
        p += 1
    elif schur < 0:
        q += 1
    else:
        z += 1
    return B_new, schur, _tidy(B.det() * schur), Signature(p, q, z)


def edge_addition(
    B: sp.Matrix, i: int, j: int, c: object
) -> tuple[sp.Matrix, sp.Expr, Signature]:
    """Add an edge (i, j) with cosine c != 0: B' = B - 2c (e_i e_j^T + e_j e_i^T).

    With a = (B^-1)_ij, b = (B^-1)_ii, d = (B^-1)_jj:
    det B' = det B * det [[1 - 2ca, -2cd], [-2cb, 1 - 2ca]] and
    sig(B') = sig(B) + sig(L) - (1, 1, 0), L = [[-b, 1/(2c) - a], [1/(2c) - a, -d]].
    L can have signature (1, 1, 0), (0, 2, 0) or (2, 0, 0), so an added edge changes the
    number of negative eigenvalues by 0, +1 **or -1**. Needs det B != 0.
    Returns ``(B_new, det_new, signature_new)``.
    """
    B = sp.Matrix(B)
    x = _as_expr(c)
    if x == 0 or B.det() == 0:
        raise ValueError("edge_addition needs c != 0 and det B != 0.")
    Bi = B.inv()
    a, b, d = Bi[i, j], Bi[i, i], Bi[j, j]
    K = sp.Matrix([[1 - 2 * x * a, -2 * x * d], [-2 * x * b, 1 - 2 * x * a]])
    L = sp.Matrix([[-b, 1 / (2 * x) - a], [1 / (2 * x) - a, -d]])
    B_new = B.copy()
    B_new[i, j] = B_new[j, i] = B[i, j] - 2 * x
    eB = np.linalg.eigvalsh(np.array(B.evalf(30), dtype=float))
    eL = np.linalg.eigvalsh(np.array(L.evalf(30), dtype=float))
    p = int((eB > 1e-9).sum()) + int((eL > 1e-9).sum()) - 1
    q = int((eB < -1e-9).sum()) + int((eL < -1e-9).sum()) - 1
    return B_new, _tidy(B.det() * K.det()), Signature(p, q, B.shape[0] - p - q)
