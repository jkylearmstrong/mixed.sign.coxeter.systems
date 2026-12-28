#!/usr/bin/env python3
"""Move the Lean pin in lean/ to the newest stable Mathlib release.

    python scripts/maintenance/latest_mathlib.py           # print "pinned newest", change nothing
    python scripts/maintenance/latest_mathlib.py --write   # also edit lean-toolchain and lakefile.toml

Mathlib tags each release with the name of the Lean version it is built on, so tag v4.36.0
goes with toolchain leanprover/lean4:v4.36.0. Release candidates are skipped. After --write,
run `lake update` in lean/ to refresh the manifest. The weekly workflow
.github/workflows/lean-latest.yml does this on a throwaway checkout.
"""

from __future__ import annotations

import argparse
import re
import subprocess
from collections.abc import Iterable
from pathlib import Path

LEAN = Path(__file__).resolve().parents[2] / "lean"
MATHLIB = "https://github.com/leanprover-community/mathlib4"
STABLE = re.compile(r"v(\d+)\.(\d+)\.(\d+)")
MATHLIB_REV = re.compile(r'(name = "mathlib"\n(?:(?!\[).*\n)*?rev = ")([^"]+)(")')


def version(tag: str) -> tuple[int, int, int] | None:
    """(4, 36, 0) for v4.36.0, and None for release candidates and other tags."""
    m = STABLE.fullmatch(tag)
    return (int(m[1]), int(m[2]), int(m[3])) if m else None


def newest(tags: Iterable[str]) -> str:
    """The newest stable tag, compared as numbers (v4.10.0 is newer than v4.9.0)."""
    stable = {v: t for t in tags if (v := version(t))}
    if not stable:
        raise ValueError("no stable release tag found")
    return stable[max(stable)]


def remote_tags() -> list[str]:
    out = subprocess.run(
        ["git", "ls-remote", "--tags", "--refs", MATHLIB, "v4.*"],
        check=True, capture_output=True, text=True,
    ).stdout
    return [line.rsplit("/", 1)[1] for line in out.splitlines()]


def pinned(lakefile: str) -> str:
    m = MATHLIB_REV.search(lakefile)
    if not m:
        raise ValueError("no Mathlib rev found in lakefile.toml")
    return m[2]


def repin(lakefile: str, tag: str) -> str:
    pinned(lakefile)
    return MATHLIB_REV.sub(rf"\g<1>{tag}\g<3>", lakefile)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--write", action="store_true", help="edit the pin in lean/")
    args = parser.parse_args()
    path = LEAN / "lakefile.toml"
    lakefile = path.read_text(encoding="utf-8")
    tag = newest(remote_tags())
    print(pinned(lakefile), tag)
    if args.write:
        path.write_text(repin(lakefile, tag), encoding="utf-8")
        (LEAN / "lean-toolchain").write_text(f"leanprover/lean4:{tag}\n", encoding="utf-8")


if __name__ == "__main__":
    main()
