"""Check the theorem on signed cycles (notebooks/04-signed-cycles.qmd) with SnapPy.

For every sign pattern and every order of the nodes (up to conjugacy):

1. annular braids, 3 to 7 nodes: is the mapping torus hyperbolic?
2. the surface of notebook 1, 3 to 6 nodes, built without braids: the same question;
3. volumes, 3 to 6 nodes and both signs: the mapping torus should have twice the volume of the
   once-punctured torus bundle with monodromy ``cycle_monodromy``.

Writes data/signed_cycle_census.json. Under a minute on 4 cores; needs `pip install -e ".[surfaces]"`.
"""

from __future__ import annotations

import json
from collections import Counter
from importlib.metadata import version
from itertools import product
from multiprocessing import Pool
from pathlib import Path

import snappy

from mixed_sign_coxeter import (
    MixedSignCoxeterGraph,
    TwistSurface,
    annular_mapping_torus,
    is_hyperbolic_bundle,
)

OUT = Path(__file__).resolve().parents[2] / "data" / "signed_cycle_census.json"
BRAID_NODES, SURFACE_NODES, TRIES = 7, 6, 40
Job = tuple[tuple[int, ...], int]


def jobs(largest: int) -> list[Job]:
    return [(s, k) for n in range(3, largest + 1) for s in product((1, -1), repeat=n) for k in range(1, n)]


def braid(job: Job) -> tuple[int, bool, bool]:
    M = annular_mapping_torus(*job)
    found = False
    for _ in range(TRIES):
        found = M.solution_type() == "all tetrahedra positively oriented"
        if found:
            break
        M.randomize()
    return len(job[0]), len(set(job[0])) == 2, found


def surface(job: Job) -> tuple[int, bool, bool]:
    signs, k = job
    n = len(signs)
    order = [*range(k), *range(n - 1, k - 1, -1)]
    place = {v: i for i, v in enumerate(order)}
    edges = [(min(a, b), max(a, b), 3) for a, b in ((place[v], place[(v + 1) % n]) for v in range(n))]
    graph = MixedSignCoxeterGraph([signs[v] for v in order], edges)
    return n, len(set(signs)) == 2, is_hyperbolic_bundle(TwistSurface(graph))


def volume_gap(job: Job) -> float:
    word = "".join("LL" if s > 0 else "RR" for s in job[0])
    expected = 2 * snappy.Manifold("b++" + word).high_precision().volume()
    return abs(float(annular_mapping_torus(*job).high_precision().volume() - expected))


def tally(rows: list[tuple[int, bool, bool]]) -> list[dict[str, object]]:
    return [dict(zip(("nodes", "mixed", "hyperbolic", "count"), (*k, c))) for k, c in sorted(Counter(rows).items())]


def main() -> None:
    mixed = [j for j in jobs(SURFACE_NODES) if len(set(j[0])) == 2]
    with Pool() as pool:
        gaps = pool.map(volume_gap, mixed, chunksize=8)
        result = {
            "snappy": version("snappy"),
            "braids": tally(pool.map(braid, jobs(BRAID_NODES), chunksize=8)),
            "surfaces": tally(pool.map(surface, jobs(SURFACE_NODES), chunksize=8)),
            "volumes": {"checked": len(gaps), "within_1e-9": sum(g < 1e-9 for g in gaps)},
        }
    OUT.write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=1))


if __name__ == "__main__":
    main()
