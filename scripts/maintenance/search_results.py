"""Record the counts of the exhaustive graph searches in ``data/search_results.json``.

The pages quote these counts from the file, because the searches take several minutes.
``tests/test_project_facts.py`` re-runs the quick ones and compares them with the file
(all of them with ``MSC_SLOW=1``).

Usage::

    python scripts/maintenance/search_results.py     # re-run every search and rewrite the file
"""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / "data" / "search_results.json"

QUESTION_3_35_NODES = (4, 5, 6)
FINITE_RANKS = (3, 4)
SIMPLY_LACED_RANKS = (5, 6)


def question_3_35(n: int) -> dict[str, int]:
    """Counts of the Question 3.35 search on connected graphs with a cycle and ``n`` nodes."""
    from mixed_sign_coxeter.principal_search import search_question_3_35

    summary = search_question_3_35(n)
    return {"graphs": summary.graphs, **dict(sorted(summary.counts().items()))}


def finite_beyond_tables(rank: int) -> int:
    """Finite graphs of this rank that are in neither Table A.1, Table A.2 nor Figure A.1."""
    from mixed_sign_coxeter.finite_search import search_finite_graphs

    return sum(g.catalog_source == "new" for g in search_finite_graphs(rank).finite)


def simply_laced_beyond_tables(rank: int) -> int:
    """Finite all-negative simply-laced graphs of this rank that are not bipartite."""
    from mixed_sign_coxeter.finite_search import simply_laced_negative_finite

    return sum(not bipartite for _, _, bipartite in simply_laced_negative_finite(rank))


def main() -> None:
    results = {
        "question_3_35": {str(n): question_3_35(n) for n in QUESTION_3_35_NODES},
        "finite_beyond_tables": {str(r): finite_beyond_tables(r) for r in FINITE_RANKS},
        "simply_laced_beyond_tables": {
            str(r): simply_laced_beyond_tables(r) for r in SIMPLY_LACED_RANKS
        },
    }
    RESULTS.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {RESULTS.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
