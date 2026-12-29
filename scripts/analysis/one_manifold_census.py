"""Checks for notebooks/05-one-manifold.qmd, with SnapPy and curve iteration.

1. Volume of the braid mapping torus X for sign patterns with r blocks of each sign, against the
   bound 4 r v8. X has twice the volume of a once-punctured torus bundle (notebook 4).
2. Volume of the mapping torus of the surface map, against 8 r v8.
3. Stretch factor of every node order of every mixed-sign cycle with 3 to 6 nodes (estimates).

Writes data/one_manifold_census.json. Under a minute on 4 cores; needs `pip install -e ".[surfaces]"`.
"""

from __future__ import annotations

import json
from importlib.metadata import version
from itertools import product
from multiprocessing import Pool
from pathlib import Path

import snappy

from mixed_sign_coxeter import MixedSignCoxeterGraph, TwistSurface, sign_runs

OUT = Path(__file__).resolve().parents[2] / "data" / "one_manifold_census.json"
BLOCKS = {1: (*range(1, 13), 30), 2: (1, 2, 5, 12)}
Signs = tuple[int, ...]


def bundle_volume(blocks: tuple[int, ...]) -> float:
    word = "".join(("LL" if i % 2 == 0 else "RR") * a for i, a in enumerate(blocks))
    return 2 * float(snappy.Manifold("b++" + word).volume())


def representative(signs: Signs) -> Signs:
    """One sign pattern for each class under rotation, reversal and a global sign change."""
    n = len(signs)
    return max(tuple(e * x for x in t[i:] + t[:i]) for e in (1, -1) for t in (signs, signs[::-1]) for i in range(n))


def cycle(job: tuple[Signs, int]) -> tuple[Signs, int, float | None, float | None]:
    """Sign pattern, ascents, stretch estimate, and volume of the surface mapping torus (n <= 5)."""
    signs, k = job
    n = len(signs)
    place = {v: i for i, v in enumerate([*range(k), *range(n - 1, k - 1, -1)])}
    edges = [(min(a, b), max(a, b), 3) for a, b in ((place[v], place[(v + 1) % n]) for v in range(n))]
    ordered = [signs[v] for v in sorted(range(n), key=place.__getitem__)]
    surface = TwistSurface(MixedSignCoxeterGraph(ordered, edges))
    volume = float(surface.mapping_torus().volume()) if n <= 5 else None
    return signs, k, surface.stretch_estimate(), volume


def main() -> None:
    patterns = sorted({representative(s) for n in range(3, 7) for s in product((1, -1), repeat=n) if len(set(s)) == 2},
                      key=lambda s: (len(s), s))
    blocks = [b for r, sizes in BLOCKS.items() for b in product(sizes, repeat=2 * r)]
    with Pool() as pool:
        rows = pool.map(cycle, [(s, k) for s in patterns for k in range(1, len(s))], chunksize=1)
        volumes = pool.map(bundle_volume, blocks, chunksize=4)
    result = {
        "snappy": version("snappy"),
        "volumes": [{"r": r, "patterns": sum(len(b) == 2 * r for b in blocks), "longest_block": max(sizes),
                     "largest": round(max(v for b, v in zip(blocks, volumes) if len(b) == 2 * r), 6)}
                    for r, sizes in BLOCKS.items()],
        "cycles": [{"signs": "".join("+" if x > 0 else "-" for x in s),
                    "r": len(sign_runs(s, cyclic=True)) // 2,
                    "stretch": [round(row[2], 3) if row[2] else None for row in rows if row[0] == s],
                    "surface_volumes": [round(row[3], 6) for row in rows if row[0] == s and row[3] is not None]}
                   for s in patterns],
    }
    OUT.write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
