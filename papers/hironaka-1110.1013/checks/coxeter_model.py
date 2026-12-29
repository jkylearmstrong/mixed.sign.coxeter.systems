"""The matrices of arXiv:1110.1013, written from the paper and not from this repository's package.

Vertices are 0, ..., n-1 in the paper's order. Matrices act on columns: column j is the image of v_j.
"""

from __future__ import annotations

import numpy as np
import sympy as sp

x = sp.symbols("x")
Edges = list[tuple[int, int]]


def adjacency(n: int, edges: Edges) -> sp.Matrix:
    A = sp.zeros(n)
    for i, j in edges:
        A[i, j] = A[j, i] = 1
    return A


def reorder(edges: Edges, order: list[int]) -> Edges:
    place = {v: i for i, v in enumerate(order)}
    return [(place[a], place[b]) for a, b in edges]


def u_matrix(n: int, edges: Edges, s: list[int]) -> sp.Matrix:
    """U = I_s - A^+, p. 8."""
    return sp.diag(*s) - adjacency(n, edges).upper_triangular(1)


def reflection(n: int, edges: Edges, s: list[int], i: int) -> sp.Matrix:
    """s_i(v_j) = -v_j if i = j, and v_j + s(i) a_ij v_i otherwise, p. 8."""
    M, A = sp.eye(n), adjacency(n, edges)
    for j in range(n):
        M[i, j] = -1 if i == j else s[i] * A[i, j]
    return M


def artin(n: int, edges: Edges, i: int) -> sp.Matrix:
    """rho(sigma_i)(v_j) = v_j + F(v_i, v_j) v_i with F = A^+ - A^-, p. 10."""
    M, A = sp.eye(n), adjacency(n, edges)
    for j in range(n):
        if i != j:
            M[i, j] = A[i, j] if i < j else -A[i, j]
    return M


def f_map(n: int, edges: Edges, s: list[int], c, i: int) -> sp.Matrix:
    """f_i^(c)(v_j) = v_j - s(i) B_c(i, j) v_i with B_c = U + c U^T, p. 10."""
    U = u_matrix(n, edges, s)
    B, M = U + c * U.T, sp.eye(n)
    for j in range(n):
        M[i, j] -= s[i] * B[i, j]
    return M


def product(factors) -> sp.Matrix:
    out = None
    for f in factors:
        out = f if out is None else out * f
    return out


def coxeter_element(n: int, edges: Edges, s: list[int]) -> sp.Matrix:
    return product(reflection(n, edges, s, i) for i in range(n))


def artin_element(n: int, edges: Edges, s: list[int]) -> sp.Matrix:
    return product(artin(n, edges, i) ** s[i] for i in range(n))


def radius(M: sp.Matrix) -> float:
    return float(max(abs(np.linalg.eigvals(np.array(M, dtype=float)))))


def house(coefficients: list[int]) -> float:
    return float(max(abs(np.roots(coefficients))))


def signature(n: int, edges: Edges, s: list[int]) -> tuple[int, int, int]:
    """Numbers of positive, negative and zero eigenvalues of B = U + U^T, computed exactly."""
    U = u_matrix(n, edges, s)
    coefficients = (U + U.T).charpoly(x).all_coeffs()
    zero = next(i for i, c in enumerate(reversed(coefficients)) if c != 0)
    signs = [sp.sign(c) for c in coefficients if c != 0]  # all roots are real: Descartes is exact
    positive = sum(a != b for a, b in zip(signs, signs[1:]))
    return positive, n - zero - positive, zero


def twist_graph(m: int, k: int) -> tuple[int, Edges]:
    """T_m^(k) of Figure 15: m-1 columns of km-1 vertices, ordered up each column."""
    rows, cols, edges = k * m - 1, m - 1, []
    for c in range(cols):
        for r in range(rows):
            v = c * rows + r
            if r + 1 < rows:
                edges.append((v, v + 1))
            if c + 1 < cols:
                edges.append((v, v + rows))
                if r + 1 < rows:
                    edges.append((v, v + rows + 1))
    return rows * cols, edges


def gamma_graph(k: int) -> tuple[int, Edges]:
    """Gamma_k of Figure 24, read from the drawing: top row 0..N-1, bottom row N..2N-1, N = 3k-1."""
    N = 3 * k - 1
    edges = [(i, i + 1) for i in range(N - 1)] + [(N + i, N + i + 1) for i in range(N - 1)]
    for i in range(N - 1):
        edges += [(i, N + i + 1), (i + 1, N + i + 1)]
    return 2 * N, edges


def polynomial(terms: dict[int, int]) -> list[int]:
    return [terms.get(d, 0) for d in range(max(terms), -1, -1)]


def lt(n: int) -> list[int]:
    """x^2n - x^(n+1) - x^n - x^(n-1) + 1, the polynomial LT of Section 1.4 with g = n."""
    return polynomial({2 * n: 1, n + 1: -1, n: -1, n - 1: -1, 0: 1})
