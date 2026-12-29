"""Compare the Lean matrix `PennerData.transitionNat` with the Python one, entry by entry.

    python checks/compare_with_lean.py      # needs `lake build` in ../lean first
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

from penner_sequence import SAMPLES, PennerData

LEAN = Path(__file__).resolve().parents[1] / "lean"


def lean_program(cases: list[tuple[PennerData, int, str]]) -> str:
    out = ["import ValdiviaPenner", "open ValdiviaPenner"]
    for p, m, expr in cases:
        cd = "![" + ", ".join("![" + ", ".join(map(str, row)) + "]" for row in p.cd) + "]"
        g1, g2 = ("![" + ", ".join(map(str, g)) + "]" for g in (p.g1, p.g2))
        word = ", ".join(f".inl {w}" if w < p.r else f".inr {w - p.r}" for w in p.word)
        curves = [f".inl (.inl {c})" for c in range(p.r)] + [f".inl (.inr {d})" for d in range(p.s)] + ["gam"]
        out.append(
            f"#eval let P : PennerData (Fin {p.r}) (Fin {p.s}) := ⟨{cd}, {g1}, {g2}, [{word}]⟩\n"
            f"  let c : List (Curve (Fin {p.r}) (Fin {p.s})) := [{', '.join(curves)}]\n"
            f"  let idx := (List.range {m}).flatMap fun (j : ℕ) => c.map fun k => ((j : ZMod {m}), k)\n"
            f"  IO.println (toString ({expr}))"
        )
    return "\n".join(out) + "\n"


def main() -> int:
    """Lean evaluates a matrix product entry by entry without caching, so the full product is
    compared on the smallest sample and its factors (every twist and the rotation) on all samples."""
    cases, expected = [], []
    for p in SAMPLES.values():
        for m in (2, 3, 4):
            cases.append((p, m, "idx.map fun x => idx.map fun y => idx.map fun z => P.twistNat x y z"))
            expected.append([p.twist(m, x) for x in range(m * p.size)])
            cases.append((p, m, f"idx.map fun y => idx.map fun z => rotNat (Fin {p.r}) (Fin {p.s}) {m} y z"))
            expected.append(p.rotation(m))
    smallest = SAMPLES["one curve each"]
    for m in (2, 3):
        cases.append((smallest, m, f"idx.map fun y => idx.map fun z => P.transitionNat {m} y z"))
        expected.append(smallest.transition(m))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Compare.lean"
        path.write_text(lean_program(cases), encoding="utf-8")
        run = subprocess.run(["lake", "env", "lean", str(path)], cwd=LEAN, capture_output=True, text=True, encoding="utf-8")
    if run.returncode:
        print(run.stdout + run.stderr, file=sys.stderr)
        return 1
    text = run.stdout
    decoder, pos, found = json.JSONDecoder(), 0, []
    while (pos := text.find("[[", pos)) >= 0:
        value, pos = decoder.raw_decode(text, pos)
        found.append(value)
    bad = [i for i, (want, got) in enumerate(zip(expected, found, strict=True)) if want != got]
    print(f"{len(cases) - len(bad)} of {len(cases)} comparisons agree with Lean, entry by entry")
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
