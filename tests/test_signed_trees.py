"""The exact case analysis for signed trees (signed_trees.py) and its census in data/."""

import json
from fractions import Fraction
from itertools import product
from pathlib import Path

import numpy as np
import pytest

from mixed_sign_coxeter import MixedSignCoxeterGraph, chain_fraction, exceptional_family, trees

ROOT = Path(__file__).resolve().parents[1]


def test_number_of_trees():
    assert [len(trees(n)) for n in range(1, 9)] == [1, 1, 1, 2, 3, 6, 11, 23]  # OEIS A000055


def test_chain_fraction():
    assert chain_fraction([1, 1, 1]) == Fraction(4, 3)
    assert chain_fraction([1, -1]) == Fraction(5, 2)  # the figure-eight knot


def test_exceptions_are_the_definite_and_semidefinite_trees():
    for n in range(2, 8):
        for edges in trees(n):
            for signs in product((1, -1), repeat=n):
                graph = MixedSignCoxeterGraph(signs, [(a, b, 3) for a, b in edges])
                eigenvalues = np.linalg.eigvalsh(graph.B_numpy())
                indefinite = eigenvalues[0] < -1e-9 and eigenvalues[-1] > 1e-9
                assert (exceptional_family(graph) is None) == indefinite


def test_named_trees():
    assert exceptional_family(MixedSignCoxeterGraph.A_n(5)) == "I"
    assert exceptional_family(MixedSignCoxeterGraph.D_n(6)) == "III"
    assert exceptional_family(MixedSignCoxeterGraph.E_n(8)) == "III"
    assert exceptional_family(MixedSignCoxeterGraph.E_n(9)) == "III"  # affine E8
    assert exceptional_family(MixedSignCoxeterGraph.E_n(10)) is None
    affine_d6 = [(0, 2, 3), (1, 2, 3), (2, 3, 3), (3, 4, 3), (4, 5, 3), (4, 6, 3)]
    assert exceptional_family(MixedSignCoxeterGraph("+" * 7, affine_d6)) == "II"
    assert exceptional_family(MixedSignCoxeterGraph("+++-+++", affine_d6)) is None
    with pytest.raises(ValueError, match="tree"):
        exceptional_family(MixedSignCoxeterGraph.A_tilde(3))


def test_census_agrees_with_the_theorem():
    census = json.loads((ROOT / "data" / "signed_tree_census.json").read_text(encoding="utf-8"))
    for key in ("exact", "numerical"):
        assert all((r["result"] == "hyperbolic") == (r["form"] == "indefinite") for r in census[key])
        for n in {r["nodes"] for r in census[key]}:
            assert sum(r["count"] for r in census[key] if r["nodes"] == n) == len(trees(n)) * 2 ** (n - 1)
