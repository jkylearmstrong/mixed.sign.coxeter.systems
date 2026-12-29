"""Check the theorem on signed trees (notebooks/03-signed-trees.qmd) in two independent ways.

1. The exact case analysis of ``signed_trees.exceptional_family`` on every signed tree with up to
   10 nodes, against the signature of the bilinear form.
2. SnapPy's search for a hyperbolic structure on the mapping torus, for every signed tree with up
   to 7 nodes, with a random ribbon structure.

Writes data/signed_tree_census.json. About half a minute on 4 cores; needs `pip install -e ".[surfaces]"`.
"""

from __future__ import annotations

import json
import random
from collections import Counter
from importlib.metadata import version
from itertools import product
from multiprocessing import Pool
from pathlib import Path

import numpy as np

from mixed_sign_coxeter import (
    MixedSignCoxeterGraph,
    TwistSurface,
    exceptional_family,
    is_hyperbolic_bundle,
    trees,
)

OUT = Path(__file__).resolve().parents[2] / "data" / "signed_tree_census.json"
EXACT_NODES, SNAPPY_NODES, SEED = 10, 7, 20261229
Job = tuple[tuple[int, ...], tuple[tuple[int, int], ...]]


def jobs(largest: int) -> list[Job]:
    """Every tree and sign choice with the first sign +; the others are mirror images."""
    return [((1, *s), edges) for n in range(2, largest + 1) for edges in trees(n)
            for s in product((1, -1), repeat=n - 1)]


def form(job: Job) -> str:
    """'definite', 'semidefinite' or 'indefinite'. The eigenvalues of these integer forms are
    either 0 or far from it at this size."""
    signs, edges = job
    B = np.diag([2.0 * s for s in signs])
    for a, b in edges:
        B[a, b] = B[b, a] = -1
    low, high = (np.linalg.eigvalsh(B)[i] for i in (0, -1))
    if low > 1e-9 or high < -1e-9:
        return "definite"
    return "semidefinite" if low > -1e-9 or high < 1e-9 else "indefinite"


def graph_of(job: Job) -> MixedSignCoxeterGraph:
    return MixedSignCoxeterGraph(job[0], [(a, b, 3) for a, b in job[1]])


def exact(job: Job) -> tuple[int, bool, str, str]:
    return len(job[0]), len(set(job[0])) == 2, form(job), exceptional_family(graph_of(job)) or "hyperbolic"


def numerical(job: Job) -> tuple[int, bool, str, str]:
    rng = random.Random(f"{SEED}{job}")
    edges = sorted(job[1])
    ribbon = [[k for k, e in enumerate(edges) if v in e] for v in range(len(job[0]))]
    for r in ribbon:
        rng.shuffle(r)
    found = is_hyperbolic_bundle(TwistSurface(graph_of(job), ribbon))
    return len(job[0]), len(set(job[0])) == 2, form(job), "hyperbolic" if found else "not found"


def tally(rows: list[tuple[int, bool, str, str]]) -> list[dict[str, object]]:
    return [dict(zip(("nodes", "mixed", "form", "result", "count"), (*k, c)))
            for k, c in sorted(Counter(rows).items())]


def main() -> None:
    with Pool() as pool:
        result = {
            "snappy": version("snappy"), "seed": SEED,
            "exact": tally(pool.map(exact, jobs(EXACT_NODES), chunksize=64)),
            "numerical": tally(pool.map(numerical, jobs(SNAPPY_NODES), chunksize=4)),
        }
    OUT.write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8")
    for key in ("exact", "numerical"):
        print(key, *result[key], sep="\n  ")


if __name__ == "__main__":
    main()
