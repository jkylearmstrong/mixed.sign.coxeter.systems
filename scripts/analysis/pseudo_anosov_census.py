"""Which connected signed graphs give pseudo-Anosov twist products?

Builds the surface and twist product of every ordered signed simply-laced graph with 2 to 4
nodes (all signs, all ribbon structures), a random sample with 5 to 7 nodes, and every signed
path with up to 7 nodes. SnapPy then looks for a hyperbolic structure on each mapping torus.
Writes data/pseudo_anosov_census.json, which notebooks/02-pseudo-anosov-census.qmd reads.

    pip install -e ".[surfaces]"
    python scripts/analysis/pseudo_anosov_census.py      # about 4 minutes on 4 cores
"""

from __future__ import annotations

import json
import random
from collections import Counter
from collections.abc import Iterator
from importlib.metadata import version
from itertools import combinations, product
from multiprocessing import Pool
from pathlib import Path

from mixed_sign_coxeter import (
    MixedSignCoxeterGraph,
    TwistSurface,
    fast_integer_group_order,
    is_hyperbolic_bundle,
    ribbon_structures,
)

OUT = Path(__file__).resolve().parents[2] / "data" / "pseudo_anosov_census.json"
SEED = 20261229
SAMPLE = {5: 1500, 6: 400, 7: 300}
Job = tuple[tuple[int, ...], tuple[tuple[int, int], ...], tuple[tuple[int, ...], ...]]


def graph_of(signs: tuple[int, ...], edges: tuple[tuple[int, int], ...]) -> MixedSignCoxeterGraph:
    return MixedSignCoxeterGraph(signs, [(a, b, 3) for a, b in edges])


def connected(n: int, edges: tuple[tuple[int, int], ...]) -> bool:
    seen, todo = {0}, [0]
    while todo:
        v = todo.pop()
        for e in edges:
            if v in e and (w := e[0] + e[1] - v) not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == n


def exhaustive(n: int) -> Iterator[Job]:
    pairs = list(combinations(range(n), 2))
    for r in range(n - 1, len(pairs) + 1):
        for edges in combinations(pairs, r):
            if connected(n, edges):
                for signs in product((1, -1), repeat=n):
                    for ribbon in ribbon_structures(graph_of(signs, edges)):
                        yield signs, edges, ribbon


def sample(n: int, count: int, rng: random.Random) -> Iterator[Job]:
    """Random labelled graphs; for n >= 6 at most two edges more than a tree, to keep them small."""
    pairs = list(combinations(range(n), 2))
    while count:
        r = rng.randint(n - 1, len(pairs) if n == 5 else n + 1)
        edges = tuple(sorted(rng.sample(pairs, r)))
        if not connected(n, edges):
            continue
        signs = tuple(rng.choice((1, -1)) for _ in range(n))
        ribbon = []
        for v in range(n):
            at_v = [k for k, e in enumerate(edges) if v in e]
            rng.shuffle(at_v)
            ribbon.append(tuple(at_v))
        yield signs, edges, tuple(ribbon)
        count -= 1


def run(job: Job) -> dict[str, object]:
    signs, edges, ribbon = job
    graph = graph_of(signs, edges)
    surface = TwistSurface(graph, ribbon)
    return {
        "signs": signs, "edges": edges, "ribbon": ribbon,
        "mixed": len(set(signs)) == 2,
        "radius_one": graph.spectrum_on_unit_circle(),  # exact (Kronecker)
        "hyperbolic": is_hyperbolic_bundle(surface),
        "genus": surface.genus, "boundary": surface.boundary_components,
    }


def tally(records: list[dict[str, object]]) -> list[dict[str, object]]:
    keys = ("mixed", "radius_one", "hyperbolic")
    counts = Counter((len(r["signs"]), *(r[k] for k in keys)) for r in records)  # type: ignore[arg-type]
    return [dict(zip(("nodes", *keys, "count"), (*k, c))) for k, c in sorted(counts.items())]


def finite_groups(records: list[dict[str, object]]) -> list[dict[str, object]]:
    """Graphs with a finite reflection group whose twist product still looks pseudo-Anosov."""
    out = {}
    for r in records:
        key = (r["signs"], r["edges"])
        if r["hyperbolic"] and not r["mixed"] and key not in out:
            order = fast_integer_group_order(graph_of(*key), max_elements=5000)  # type: ignore[arg-type]
            out[key] = None if order is None else {**r, "group_order": order}
    return [r for r in out.values() if r]


def main() -> None:
    rng = random.Random(SEED)
    small = [j for n in (2, 3, 4) for j in exhaustive(n)]
    large = [j for n, c in SAMPLE.items() for j in sample(n, c, rng)]
    paths = [(s, tuple((i, i + 1) for i in range(n - 1)),
              tuple(tuple(k for k in (v - 1, v) if 0 <= k < n - 1) for v in range(n)))
             for n in range(2, 8) for s in product((1, -1), repeat=n)]
    with Pool() as pool:
        done = pool.map(run, small + large + paths, chunksize=8)
    a, b = len(small), len(small) + len(large)
    result = {
        "snappy": version("snappy"), "seed": SEED,
        "exhaustive": tally(done[:a]), "sample": tally(done[a:b]), "paths": tally(done[b:]),
        "mixed_not_hyperbolic": [r for r in done if r["mixed"] and not r["hyperbolic"]],
        "finite_group_and_hyperbolic": finite_groups(done[:a]),
    }
    OUT.write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8")
    for key in ("exhaustive", "sample", "paths"):
        print(key, *result[key], sep="\n  ")
    print("mixed, no hyperbolic structure found:", len(result["mixed_not_hyperbolic"]))
    print("finite group and hyperbolic:", len(result["finite_group_and_hyperbolic"]))


if __name__ == "__main__":
    main()
