"""The data behind notebooks/05-one-manifold.qmd."""

import json
from pathlib import Path

import pytest
import sympy as sp

from mixed_sign_coxeter import cycle_monodromy

CENSUS = json.loads(
    (Path(__file__).resolve().parents[1] / "data" / "one_manifold_census.json").read_text(encoding="utf-8")
)
V8 = 3.663862376708876


def test_blocks_are_powers_of_two_twists():
    assert cycle_monodromy([1] * 5) == sp.Matrix([[1, 0], [10, 1]])
    assert cycle_monodromy([-1] * 5) == sp.Matrix([[1, 10], [0, 1]])


@pytest.mark.parametrize("row", CENSUS["volumes"], ids=lambda row: f"r={row['r']}")
def test_volumes_stay_below_the_bound(row):
    assert row["largest"] < 4 * row["r"] * V8


@pytest.mark.parametrize("row", CENSUS["cycles"], ids=lambda row: row["signs"])
def test_balanced_orders_stretch_least(row):
    values, n = row["stretch"], len(row["signs"])
    assert len(values) == n - 1
    assert values == pytest.approx(values[::-1], abs=0.02)
    assert min(values) == pytest.approx(values[n // 2 - 1], abs=0.02)
    assert all(v < 8 * row["r"] * V8 for v in row["surface_volumes"])
