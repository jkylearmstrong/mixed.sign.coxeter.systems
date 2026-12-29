"""Orbits of a point between mirrors, the spiral they can follow, and mutations of ordered bases.

See notebooks/06-mirrors-and-spirals.qmd.
"""

from __future__ import annotations

from collections.abc import Sequence

import numpy as np
import sympy as sp

from .reflection_system import ReflectionSystem


def reflection_path(system: ReflectionSystem, start: Sequence[int], rounds: int) -> list[sp.Matrix]:
    """The point ``start`` and its image after every single reflection, for ``rounds`` rounds.

    One round applies ``s_{n-1}`` first and ``s_0`` last, so it applies the Coxeter element
    ``s_0 s_1 ... s_{n-1}``. Every ``n``-th entry is a point of its orbit.
    """
    points = [sp.Matrix(start)]
    for _ in range(rounds):
        for s in reversed(system.generators()):
            points.append(s * points[-1])
    return points


def spiral_coordinate(system: ReflectionSystem, points: Sequence[sp.Matrix]) -> tuple[complex, np.ndarray]:
    """The largest eigenvalue ``mu`` of the Coxeter element, and ``z(v)`` with ``z(w v) = mu z(v)``.

    ``z`` is a left eigenvector, scaled so that the first point has ``z = 1``. If ``mu`` is not real, the
    orbit in the plane of ``z`` lies on a logarithmic spiral.
    """
    w = np.array(system.principal_element().tolist(), dtype=float)
    values, vectors = np.linalg.eig(w.T)
    k = max(range(len(values)), key=lambda i: (round(abs(values[i]), 9), values[i].imag))
    z = np.array([complex(np.dot(vectors[:, k], np.array(p, dtype=float).ravel())) for p in points])
    return complex(values[k]), z / z[0]


def mutate(U: sp.Matrix, i: int) -> sp.Matrix:
    """The matrix of the same form after the basis move ``(e_i, e_{i+1}) -> (e_{i+1}, e_i - a e_{i+1})``.

    ``a = u_{i,i+1} / u_{i+1,i+1}`` keeps the matrix upper triangular. The two diagonal entries,
    which are the signs, change places.
    """
    P = sp.eye(U.rows)
    P[:, i], P[:, i + 1] = P[:, i + 1], P[:, i] - (U[i, i + 1] / U[i + 1, i + 1]) * P[:, i + 1]
    return P.T * U * P
