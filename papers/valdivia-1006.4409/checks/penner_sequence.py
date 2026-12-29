"""The matrices of a Penner sequence, written from the text of arXiv:1006.4409v3.

The first version of this model was written from the printed pages before the Lean model in
``../lean`` existed, so the two can be compared. Both were written by the same AI, so agreement
shows that they say the same thing, not that the paper was read correctly.
It uses only the standard library and exact integers.

The curves of ``J_m`` are numbered piece by piece: C, then D, then the connecting curve.
Rows are images (the convention of the matrices printed on pp. 7-8).
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

Matrix = list[list[int]]


def identity(n: int) -> Matrix:
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mul(a: Matrix, b: Matrix) -> Matrix:
    cols = list(zip(*b, strict=True))
    return [[sum(x * y for x, y in zip(row, col, strict=True) if x and y) for col in cols] for row in a]


def power(a: Matrix, k: int) -> Matrix:
    out = identity(len(a))
    while k:
        if k & 1:
            out = mul(out, a)
        a = mul(a, a)
        k >>= 1
    return out


def add(*ms: Matrix) -> Matrix:
    return [[sum(entries) for entries in zip(*rows, strict=True)] for rows in zip(*ms, strict=True)]


@dataclass(frozen=True)
class PennerData:
    """``cd[c][d] = i(c, d)``, ``g1[d] = i(gamma, d)``, ``g2[d] = i(gamma, rho d)``.

    ``word`` lists the letters of omega: ``0 .. r-1`` for C, ``r .. r+s-1`` for D.
    """

    cd: Sequence[Sequence[int]]
    g1: Sequence[int]
    g2: Sequence[int]
    word: Sequence[int]

    @property
    def r(self) -> int:
        return len(self.cd)

    @property
    def s(self) -> int:
        return len(self.g1)

    @property
    def size(self) -> int:
        return self.r + self.s + 1

    def intersections(self, m: int) -> Matrix:
        k = self.size
        out = [[0] * (m * k) for _ in range(m * k)]

        def meet(a: int, b: int, n: int) -> None:
            out[a][b] += n
            out[b][a] += n

        for j in range(m):
            for c in range(self.r):
                for d in range(self.s):
                    meet(j * k + c, j * k + self.r + d, self.cd[c][d])
            for d in range(self.s):
                meet(j * k + k - 1, j * k + self.r + d, self.g1[d])
                meet(j * k + k - 1, (j + 1) % m * k + self.r + d, self.g2[d])
        return out

    def twist(self, m: int, x: int) -> Matrix:
        """Lemma 3.4: mu_y goes to mu_y + i(x, y) mu_x."""
        inter = self.intersections(m)
        out = identity(m * self.size)
        for y in range(len(out)):
            out[y][x] += inter[x][y]
        return out

    def rotation(self, m: int) -> Matrix:
        n = m * self.size
        return [[int(j == (i + self.size) % n) for j in range(n)] for i in range(n)]

    def transition(self, m: int) -> Matrix:
        """M_phi_m = M_omega M_d_gamma M_rho (p. 8)."""
        out = identity(m * self.size)
        for x in self.word:
            out = mul(out, self.twist(m, x))
        return mul(mul(out, self.twist(m, self.size - 1)), self.rotation(m))

    def block(self, a: Matrix, i: int, j: int) -> Matrix:
        """Block (i, j), numbered from 1 as in the paper."""
        k = self.size
        return [row[(j - 1) * k : j * k] for row in a[(i - 1) * k : i * k]]


def column_sums(a: Matrix) -> list[int]:
    return [sum(col) for col in zip(*a, strict=True)]


SAMPLES = {
    "one curve each": PennerData([[1]], [1], [1], [0, 1]),
    "C, D, D": PennerData([[1, 1]], [1, 0], [0, 1], [0, 1, 2]),
    "repeated letters": PennerData([[2, 1], [0, 1]], [1, 2], [1, 0], [0, 2, 1, 3, 0, 2]),
    "two C": PennerData([[1], [3]], [2], [1], [1, 2, 0]),
}
