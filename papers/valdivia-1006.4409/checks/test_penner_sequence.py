"""Python checks for arXiv:1006.4409v3. Run with ``pytest papers``."""

from __future__ import annotations

import math

import pytest
from penner_sequence import SAMPLES, column_sums, mul, power

PARAMS = pytest.mark.parametrize("p", SAMPLES.values(), ids=SAMPLES.keys())


@PARAMS
def test_printed_shapes(p):
    """p. 8: V has entries only in the last column with last row 0, Z only in the last row."""
    t = p.transition(5)
    v, z = p.block(t, 2, 2), p.block(t, 5, 2)
    assert all(x == 0 for row in v for x in row[:-1]) and v[-1][-1] == 0
    assert all(x == 0 for row in z[:-1] for x in row)
    assert not any(map(any, mul(v, v)))


@PARAMS
def test_lemma_3_5_exponent(p):
    for m in (2, 3):
        assert all(x > 0 for row in power(p.transition(m), m * m * p.size) for x in row)


@PARAMS
def test_column_sums_do_not_depend_on_m(p):
    tops = {max(column_sums(power(p.transition(m), m))) for m in range(2, 8)}
    assert len(tops) == 1


@PARAMS
def test_row_sums_give_the_lower_bound(p):
    for m in range(2, 6):
        assert min(map(sum, power(p.transition(m), m))) >= 2


def test_theorem_1_2_gives_the_lower_half_of_1_5():
    for g in range(0, 30):
        for n in range(0, 60):
            if 2 * g + n > 2 and (g, n) != (0, 3):
                assert math.log(2) / (12 * g - 12 + 4 * n) >= math.log(2) / 6 / (2 * g - 2 + n)
