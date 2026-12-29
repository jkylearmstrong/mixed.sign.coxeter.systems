"""mixed_sign_coxeter: Python library for reflection systems and mixed-sign Coxeter systems.

Everything imported here is exact (SymPy). Two modules are separate: ``numeric`` has
fast NumPy versions for sampling many graphs, and ``plotting`` draws graphs and roots
(it needs matplotlib).
"""

from .catalog import (
    A_n_sign_table,
    AnTableEntry,
    classify_signature,
    fast_integer_group_order,
    finite_even_odd_cycle_determinants,
    has_integer_generators,
    mahler_measure,
    table_a1,
    table_a2,
)
from .cosine_graph import (
    CosineCoxeterGraph,
    path3_cosine_signature,
    random_cosine,
    random_cosine_graph,
    rank3_det,
    rank3_is_degenerate,
    rank3_mixed_signature,
)
from .group import (
    element_order,
    enumerate_group,
    evaluate_word,
    find_two_deletions,
    generate_roots,
    is_positive_vector,
    length_table,
    root_sign,
    verify_prop_3_10,
)
from .mapping_class import (
    TwistSurface,
    intersection_form,
    is_hyperbolic_bundle,
    ribbon_structures,
    twist_matrix,
    twist_product,
)
from .mirrors import flip_colour, mutate, reflection_path, spiral_coordinate
from .mixed_sign import MixedSignCoxeterGraph, format_signs
from .rank_two import alternating_word, generalized_fibonacci, mixed_rank_two_power, pell
from .reflection_system import ReflectionSystem, Signature
from .sign_blocks import (
    cycle_graph,
    cycle_is_rigid,
    edge_addition,
    is_same_sign_dominant,
    node_addition,
    path_graph,
    path_is_rigid,
    path_negative_range,
    path_pivots,
    sign_block_signature,
    sign_runs,
)
from .signed_cycles import annular_braid, annular_mapping_torus, cycle_monodromy, interpolated_generator
from .signed_trees import chain_fraction, exceptional_family, trees

__all__ = [
    "spiral_coordinate",
    "reflection_path",
    "flip_colour",
    "mutate",
    "interpolated_generator",
    "cycle_monodromy",
    "annular_mapping_torus",
    "annular_braid",
    "AnTableEntry",
    "A_n_sign_table",
    "CosineCoxeterGraph",
    "MixedSignCoxeterGraph",
    "ReflectionSystem",
    "Signature",
    "TwistSurface",
    "alternating_word",
    "chain_fraction",
    "classify_signature",
    "cycle_graph",
    "cycle_is_rigid",
    "edge_addition",
    "element_order",
    "enumerate_group",
    "evaluate_word",
    "exceptional_family",
    "fast_integer_group_order",
    "has_integer_generators",
    "is_same_sign_dominant",
    "find_two_deletions",
    "finite_even_odd_cycle_determinants",
    "format_signs",
    "generalized_fibonacci",
    "generate_roots",
    "intersection_form",
    "is_hyperbolic_bundle",
    "is_positive_vector",
    "length_table",
    "mahler_measure",
    "mixed_rank_two_power",
    "node_addition",
    "path3_cosine_signature",
    "path_graph",
    "path_is_rigid",
    "path_negative_range",
    "path_pivots",
    "pell",
    "random_cosine",
    "random_cosine_graph",
    "rank3_det",
    "rank3_is_degenerate",
    "rank3_mixed_signature",
    "ribbon_structures",
    "root_sign",
    "sign_block_signature",
    "sign_runs",
    "table_a1",
    "table_a2",
    "trees",
    "twist_matrix",
    "twist_product",
    "verify_prop_3_10",
]

