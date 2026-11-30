"""The Shiny explorer's pure helpers (explorer/explorer_helpers.py), #31, #32, #39."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest
import sympy as sp

from mixed_sign_coxeter import MixedSignCoxeterGraph

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("explorer_helpers", ROOT / "explorer" / "explorer_helpers.py")
helpers = importlib.util.module_from_spec(spec)
sys.modules["explorer_helpers"] = helpers
spec.loader.exec_module(helpers)


@pytest.mark.parametrize("raw, expected", [("3", 3), (" 4 ", 4), ("oo", sp.oo), ("∞", sp.oo),
                                           ("5/2", sp.Rational(5, 2))])
def test_parse_weight_accepts(raw, expected):
    assert helpers.parse_weight_str(raw) == expected


@pytest.mark.parametrize("raw", ["", "abc", "1", "-3", "1.5", "3x"])
def test_parse_weight_rejects_instead_of_falling_back_to_3(raw):
    with pytest.raises(ValueError):
        helpers.parse_weight_str(raw)


def test_parse_edges_param_reports_bad_items():
    edges, problems = helpers.parse_edges_param("0-1,1-2:4,a-3,2-2,0-9,1-3:zz,2-3:oo", 4)
    assert edges == [(0, 1, 3), (1, 2, 4), (2, 3, sp.oo)]
    assert len(problems) == 4 and problems[0].startswith("a-3:")


def test_parse_edges_param_survives_malformed_link():
    # bare int() used to raise on this
    assert helpers.parse_edges_param("x", 3) == ([], ["x: expected u-v, got 'x'"])


def test_spectrum_matches_exact_spectral_radius():
    g = MixedSignCoxeterGraph.example_3_33()
    for order in (tuple(range(g.n)), g.bipartite_principal_order()):
        eigs = helpers.principal_spectrum(g, order)
        assert len(eigs) == g.n
        assert max(abs(z) for z in eigs) == pytest.approx(g.spectral_radius(order), abs=1e-12)


def test_registry_entries_for_preset():
    entries = helpers.registry_entries_for_preset("example_3_33")
    assert {"howlett_formula", "example_3_33_benchmark"} <= {e["id"] for e in entries}
    assert all(e["lean_symbol"] and e["lean_url"] for e in entries)
    assert helpers.registry_entries_for_preset("no_such_preset") == []
