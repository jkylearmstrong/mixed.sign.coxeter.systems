"""Fast floating-point companions to the exact classes, for sampling and interactive use.

The rest of the package is exact (SymPy). When a question needs thousands of random
graphs, or an answer while someone drags a vertex, build the form as a NumPy array here
instead. The conventions are the same: B[i, i] = 2 * sign(i), and an edge with cosine c
(or label m, c = cos(pi / m)) has B[i, j] = -2 c.

>>> B = path_form([1, 1, 1, -1], [0.9, 0.9, 0.1])
>>> form_signature(B)
(2, 2, 0)

Results are only as good as double precision. Use ``CosineCoxeterGraph`` or
``MixedSignCoxeterGraph`` when an eigenvalue may be exactly zero.

This module imports nothing but NumPy and the standard library, because the browser
explorer (``website/explorer.qmd``) ships this very file to Pyodide.
"""

from __future__ import annotations

import math
from collections import deque
from collections.abc import Iterable, Mapping, Sequence

import numpy as np


def cosine_form(signs: Sequence[int], cosines: Mapping[tuple[int, int], float]) -> np.ndarray:
    """The form B of the graph with node signs +1/-1 and cosine ``cosines[i, j]`` on edge i - j."""
    B = np.diag([2.0 * float(s) for s in signs])
    for (i, j), c in cosines.items():
        if i == j:
            raise ValueError(f"({i}, {j}) is not an edge.")
        B[i, j] = B[j, i] = -2.0 * float(c)
    return B


def label_form(signs: Sequence[int], edges: Iterable[tuple[int, int, float]]) -> np.ndarray:
    """The form B with edge labels m >= 2 given as ``(i, j, m)``; use ``math.inf`` for m = oo."""
    return cosine_form(signs, {(i, j): math.cos(math.pi / float(m)) for i, j, m in edges})


def path_form(signs: Sequence[int], cosines: Sequence[float]) -> np.ndarray:
    """The form of the path 0 - 1 - ... - (n-1), with ``cosines[k]`` on edge k - (k+1)."""
    if len(cosines) != len(signs) - 1:
        raise ValueError(f"A path on {len(signs)} nodes has {len(signs) - 1} edges, "
                         f"got {len(cosines)} cosines.")
    return cosine_form(signs, {(k, k + 1): c for k, c in enumerate(cosines)})


def cycle_form(signs: Sequence[int], cosines: Sequence[float]) -> np.ndarray:
    """The form of the cycle 0 - 1 - ... - (n-1) - 0; the last cosine is on the closing edge."""
    n = len(signs)
    if n < 3 or len(cosines) != n:
        raise ValueError("A cycle needs n >= 3 nodes and n cosines.")
    return cosine_form(signs, {(k, (k + 1) % n): c for k, c in enumerate(cosines)})


def form_signature(B: np.ndarray, tol: float = 1e-9) -> tuple[int, int, int]:
    """Numbers of positive, negative and zero eigenvalues of B; |eigenvalue| <= tol is zero."""
    e = np.linalg.eigvalsh(B)
    p, q = int((e > tol).sum()), int((e < -tol).sum())
    return p, q, len(e) - p - q


def bipartition(
    n: int, edges: Iterable[tuple[int, int, float]]
) -> tuple[list[int], list[int]] | None:
    """The two colour classes of a graph with edges ``(i, j, m)``, or None if it has an odd cycle."""
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v, _ in edges:
        adj[u].append(v)
        adj[v].append(u)
    colour = [-1] * n
    classes: tuple[list[int], list[int]] = ([], [])
    for start in range(n):
        if colour[start] != -1:
            continue
        colour[start] = 0
        queue = deque([start])
        while queue:
            u = queue.popleft()
            classes[colour[u]].append(u)
            for v in adj[u]:
                if colour[v] == -1:
                    colour[v] = 1 - colour[u]
                    queue.append(v)
                elif colour[v] == colour[u]:
                    return None
    return classes


def principal_matrix(B: np.ndarray, order: Sequence[int] | None = None) -> np.ndarray:
    """The principal element s_{order[0]} s_{order[1]} ... of the form B, by Howlett's formula.

    Theorem 1.1: w = -U^{-1} U^T, where U is the upper triangle of B with half its
    diagonal. The result is in the original basis whatever the order, and does not change
    if B is scaled. Exact version: ``ReflectionSystem.principal_element``.
    """
    n = len(B)
    perm = list(range(n)) if order is None else list(order)
    if sorted(perm) != list(range(n)):
        raise ValueError("order must be a permutation of 0..n-1.")
    P = np.asarray(B, dtype=float)[np.ix_(perm, perm)]
    U = np.triu(P, 1) + np.diag(np.diag(P) / 2.0)
    w = -np.linalg.solve(U, U.T)
    inverse = np.argsort(perm)
    return w[np.ix_(inverse, inverse)]


def matrix_order(M: np.ndarray, max_order: int = 1000, tol: float = 1e-9) -> int | None:
    """The least k <= max_order with M^k = I up to ``tol``, or None.

    Much faster than the exact ``element_order`` when the entries are messy algebraic
    numbers. None means "no order up to max_order", not "infinite order".
    """
    M = np.asarray(M, dtype=float)
    identity = np.eye(len(M))
    power = identity
    for k in range(1, max_order + 1):
        power = power @ M
        if np.allclose(power, identity, rtol=0, atol=tol):
            return k
    return None


def circle_positions(n: int) -> dict[int, tuple[float, float]]:
    """Coordinates for drawing n nodes evenly spaced on the unit circle, starting at (1, 0)."""
    return {i: (math.cos(2 * math.pi * i / n), math.sin(2 * math.pi * i / n)) for i in range(n)}
