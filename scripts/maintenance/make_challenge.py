"""Generate the `lake comparator` challenge for the dissertation's Lean theorems.

The challenge set is every Lean *theorem* named by the 107-statement index
(``original/mixed_sign_coxeter_statements_lean.csv``) or by the registry
(``data/theorems.yml``).  Definitions are not challenged: they are the trusted
vocabulary the statements are written in.

``scripts/maintenance/MakeChallenge.lean`` pretty-prints each statement with fully
qualified names, re-elaborates the text and keeps it only if the result is
identical to the kernel's statement, so ``lean/Challenge.lean`` is
human-readable *and* exact.  ``lean/Solution.lean`` proves each challenge
statement by the library theorem.  Then::

    cd lean
    lake comparator --paranoid     # Lean kernel + leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron

Design note: v0.0.1 interleaves definitions and proofs in the same modules, so
the challenge cannot import "definitions only".  Instead both the challenge and
the solution import ``MixedSignCoxeter`` and the challenged theorems get fresh
names (``Challenge.<Namespace>__<name>``).  The trusted base is therefore
Mathlib plus the project definitions that the statements mention, exactly as it
would be after a definitions/theorems split; the imported library proofs are
re-checked by every kernel because they are part of the solution's export.

Usage::

    python scripts/maintenance/make_challenge.py          # regenerate (needs `lake build`)
    python scripts/maintenance/make_challenge.py --check  # fail if the committed challenge set is stale (no Lean needed)
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "analysis"))
import dependency_graph as dg  # noqa: E402

ROOT = dg.ROOT
LEAN = ROOT / "lean"
GENERATOR = ROOT / "scripts" / "maintenance" / "MakeChallenge.lean"
NAMES = LEAN / "comparator_theorems.txt"
CONFIG = LEAN / "comparator.json"


def challenge_names() -> list[str]:
    import csv

    import yaml

    decls = {d["name"]: d for d in dg.load_lean()["declarations"]}
    names: list[str] = []
    with dg.STATEMENTS_CSV.open(newline="", encoding="utf-8") as f:
        symbols = [s for row in csv.DictReader(f) for s in dg._split(row["lean_symbol"], ";")]
    for entry in yaml.safe_load(dg.REGISTRY.read_text(encoding="utf-8"))["theorems"]:
        symbols += dg._split(entry.get("lean_symbol", ""), " / ")
    for sym in symbols:
        hit = dg.resolve_lean(sym, decls)
        if hit and decls[hit]["kind"] == "theorem" and hit not in names:
            names.append(hit)
    return names


def flat(name: str) -> str:
    return "Challenge." + name.replace(".", "__")


def config(names: list[str]) -> dict:
    return {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": [flat(n) for n in names],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    names = challenge_names()
    names_text = "\n".join(names) + "\n"
    cfg_text = json.dumps(config(names), indent=2) + "\n"
    if args.check:
        stale = [p for p, t in ((NAMES, names_text), (CONFIG, cfg_text))
                 if not p.exists() or p.read_text(encoding="utf-8") != t]
        for p in stale:
            print(f"{p.relative_to(ROOT)} is stale; run python scripts/maintenance/make_challenge.py", file=sys.stderr)
        return 1 if stale else 0

    lake = shutil.which("lake")
    if lake is None:
        raise SystemExit("lake not found on PATH")
    NAMES.write_text(names_text, encoding="utf-8")
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, CHALLENGE_NAMES=str(NAMES), CHALLENGE_OUT=tmp)
        res = subprocess.run([lake, "env", "lean", str(GENERATOR)], cwd=LEAN, env=env,
                             capture_output=True, text=True)
        if res.returncode != 0:
            print(res.stdout, res.stderr, sep="\n", file=sys.stderr)
            raise SystemExit(f"lean {GENERATOR.name} failed with exit code {res.returncode}")
        failed = Path(tmp, "challenge_failed.txt").read_text(encoding="utf-8").strip()
        if failed:
            print(failed, file=sys.stderr)
            return 1
        for name in ("Challenge.lean", "Solution.lean"):
            shutil.copy(Path(tmp, name), LEAN / name)
        levels = Path(tmp, "challenge_levels.txt").read_text(encoding="utf-8").split()
    from collections import Counter
    print("printing level used (1 = most readable, 5 = fully explicit):",
          dict(sorted(Counter(levels[1::2]).items())))
    CONFIG.write_text(cfg_text, encoding="utf-8")
    print(f"{len(names)} theorems -> lean/Challenge.lean, lean/Solution.lean, lean/comparator.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
