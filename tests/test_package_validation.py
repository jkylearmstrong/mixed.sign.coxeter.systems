"""Input validation and exact cross-checks for the Python package (#30, #33, #34)."""

import os

import pytest
import sympy as sp

from mixed_sign_coxeter import MixedSignCoxeterGraph as G
from mixed_sign_coxeter import ReflectionSystem, enumerate_group, generate_roots
from mixed_sign_coxeter._graph_utils import connected, two_colouring
from mixed_sign_coxeter.finite_search import search_finite_graphs

SLOW = os.environ.get("MSC_SLOW") == "1"


@pytest.mark.parametrize(
    "build",
    [
        lambda: G.H_3(["+"] * 5),
        lambda: G.H_4(["+"] * 3),
        lambda: G.F_4(["-"] * 5),
        lambda: G.B_n(3, ["+", "-"]),
        lambda: G.D_n(4, ["+"] * 5),
        lambda: G.E_n(6, ["+"] * 7),
    ],
)
def test_named_family_rejects_wrong_number_of_signs(build):
    with pytest.raises(ValueError, match="nodes, got"):
        build()


def test_named_family_accepts_right_number_of_signs():
    assert G.H_3(["+", "-", "+"]).n == 3
    assert G.E_n(8, ["-"] * 8).n == 8


def test_generate_roots_rejects_symbolic_form():
    x = sp.Symbol("x")
    with pytest.raises(ValueError, match="free symbols"):
        generate_roots(ReflectionSystem([[2, x], [x, 2]]), 2)


def test_graph_helpers():
    assert connected(3, [(0, 1), (1, 2)])
    assert not connected(3, [(0, 1)])
    assert two_colouring(4, [(0, 1), (1, 2), (2, 3), (3, 0)]) == {0: 0, 1: 1, 3: 1, 2: 0}
    assert two_colouring(3, [(0, 1), (1, 2), (2, 0)]) is None


def _exact_order_cases(rank, max_order):
    for f in search_finite_graphs(rank).finite:
        if f.order <= max_order:
            yield f


@pytest.mark.parametrize("rank, max_order", [(3, 48)] + ([(3, 120), (4, 1152)] if SLOW else []))
def test_remark_a3_orders_match_exact_enumeration(rank, max_order):
    """The float BFS orders of Remark A.3 agree with exact SymPy enumeration.

    By default this covers the A and B types of rank 3. MSC_SLOW=1 adds H3 and all of
    rank 4 up to F4 (several minutes). H4 (order 14400) is not enumerated exactly.
    """
    cases = list(_exact_order_cases(rank, max_order))
    assert cases
    for f in cases:
        g = G(list(f.signs), [(a, b, m) for (a, b), m in f.weights])
        elements, complete = enumerate_group(g, max_elements=f.order + 1)
        assert complete and len(elements) == f.order, f


def test_has_integer_generators_separates_the_two_none_cases():
    from mixed_sign_coxeter import fast_integer_group_order, has_integer_generators

    b3 = G.B_n(3)  # an m = 4 edge: sqrt(2) entries
    assert not has_integer_generators(b3) and fast_integer_group_order(b3) is None
    a_tilde = G.A_tilde(2)  # integer generators, infinite group
    assert has_integer_generators(a_tilde) and fast_integer_group_order(a_tilde, 1000) is None
    assert fast_integer_group_order(G.A_n(3)) == 24


@pytest.mark.skipif(not SLOW, reason="about 35 s; set MSC_SLOW=1")
def test_rank_6_simply_laced_negative_matches_docs():
    """The rank-6 row of the table in notes/verifications.md (#33)."""
    from collections import Counter

    from mixed_sign_coxeter.finite_search import simply_laced_negative_finite

    found = simply_laced_negative_finite(6)
    assert Counter((t, b) for _, t, b in found) == Counter({
        ("A6", True): 1, ("D6", True): 1, ("E6", True): 1,
        ("A6", False): 10, ("D6", False): 16, ("E6", False): 19,
    })
