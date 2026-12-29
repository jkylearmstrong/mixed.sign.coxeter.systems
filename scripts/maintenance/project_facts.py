"""Counts and versions that the README and the pages quote, computed from the repository.

A page writes ``{python} facts.modules()`` and never the number itself, so a number cannot
go out of date.  ``tests/test_project_facts.py`` rejects typed ones.

Usage::

    python scripts/maintenance/project_facts.py     # print the current values
"""

from __future__ import annotations

import csv
import json
import re
from collections import Counter
from functools import cache
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
GITHUB = "https://github.com/jkylearmstrong/mixed.sign.coxeter.systems"
WORDS = ("no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
         "eleven", "twelve")


def _read(path: str) -> str:
    return (ROOT / path).read_text(encoding="utf-8")


def word(n: int) -> str:
    """``n`` in words up to twelve, and in digits after that."""
    return WORDS[n] if n < len(WORDS) else num(n)


def num(n: int) -> str:
    """``n`` with commas between the thousands."""
    return f"{n:,}"


def join(items) -> str:
    """``a, b and c``."""
    items = list(items)
    return items[0] if len(items) == 1 else f"{', '.join(items[:-1])} and {items[-1]}"


# ---------------------------------------------------------------- the repository


def version() -> str:
    """The version of the package."""
    return re.search(r'(?m)^version = "(.+)"', _read("pyproject.toml"))[1]


def lean_version() -> str:
    """The pinned Lean version, such as ``4.37.1``."""
    return _read("lean/lean-toolchain").strip().rsplit(":v", 1)[1]


def modules() -> int:
    """Lean modules of the library."""
    return len(list((ROOT / "lean" / "MixedSignCoxeter").glob("*.lean")))


def challenge_theorems() -> int:
    """Theorems in ``lean/Challenge.lean`` now (a release records its own count)."""
    return len(json.loads(_read("lean/comparator.json"))["theorem_names"])


def headline_theorems() -> int:
    """Theorems in ``lean/Headline.lean``, the short challenge for outside readers."""
    return len(json.loads(_read("lean/comparator-headline.json"))["theorem_names"])


def headline_lines() -> int:
    """Length of ``lean/Headline.lean``."""
    return len(_read("lean/Headline.lean").splitlines())


def registry_entries() -> int:
    """Headline results in ``data/theorems.yml``."""
    return len(yaml.safe_load(_read("data/theorems.yml"))["theorems"])


def scenes() -> int:
    """Scenes of the Manim deck."""
    order = re.search(r"(?ms)^SCENE_ORDER\b.*?= \((.*?)^\)", _read("slides/dissertation_deck.py"))
    return len(re.findall(r"\w+Scene\b", order[1]))


# ---------------------------------------------------------------- the dissertation


@cache
def _statements() -> list[dict[str, str]]:
    path = ROOT / "original" / "mixed_sign_coxeter_statements_lean.csv"
    with path.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


@cache
def _verdicts() -> dict[str, str]:
    data = yaml.safe_load(_read("data/fidelity.yml"))["statements"]
    return {number: entry["verdict"] for number, entry in data.items()}


def statements() -> int:
    """Numbered statements of the dissertation."""
    return len(_statements())


def with_verdict(verdict: str) -> int:
    """How many statements have this verdict in ``data/fidelity.yml``."""
    return Counter(_verdicts().values())[verdict]


def items(verdict: str) -> str:
    """The statements with this verdict: ``Remark 2.39, Example 2.52 and Example 3.33``."""
    return join(f"{row['type']} {row['number']}" for row in _statements()
                if _verdicts()[row["number"]] == verdict)


# ---------------------------------------------------------------- kernel checks


@cache
def verification_runs() -> list[dict]:
    """The checked releases, oldest first (``data/verification_runs.yml``)."""
    return yaml.safe_load(_read("data/verification_runs.yml"))["runs"]


def latest(step: str, kernel: str | None = None) -> dict:
    """The newest release on which ``step`` finished (and ``kernel`` accepted the proofs)."""
    return next(run for run in reversed(verification_runs())
                if step in run and (kernel is None or kernel in run[step]["accepted"]))


def kernels(step: str, run: dict | None = None) -> str:
    """The kernels that accepted ``step`` on ``run`` (default: the newest one)."""
    accepted = (run or latest(step))[step]["accepted"]
    return join("Lean's kernel" if k == "Lean" else f"`{k}`" for k in accepted)


def kernel_count(step: str) -> str:
    return word(len(latest(step)[step]["accepted"]))


def tag_link(run: dict) -> str:
    return f"[`{run['tag']}`]({GITHUB}/releases/tag/{run['tag']})"


def run_link(run: dict) -> str:
    return f"[run]({GITHUB}/actions/runs/{run['run']})"


def verification_table() -> str:
    """One row per checked release, newest first, as Markdown."""
    lines = ["| Release | Challenge theorems | Kernels that accept them | "
             "Whole closure (declarations) | Kernels that accept it |",
             "| :--- | ---: | :--- | ---: | :--- |"]
    for run in reversed(verification_runs()):
        source = run_link(run) if "run" in run else \
            f"[review]({GITHUB}/blob/main/notes/review-v0.0.1.md)"
        cells = [f"{tag_link(run)} ({source})"]
        if "comparator" in run:
            cells += [f"{run['challenge_theorems']}", kernels("comparator", run)]
        else:
            cells += ["—", "—"]
        if "closure" in run:
            cells += [f"{run['closure']['declarations']:,}", kernels("closure", run)]
        else:
            cells += ["—", "not finished"]
        lines.append(f"| {' | '.join(cells)} |")
    return "\n".join(lines)


# ---------------------------------------------------------------- searches


@cache
def _searches() -> dict:
    return json.loads(_read("data/search_results.json"))


def question_3_35(count: str) -> int:
    """A count of the Question 3.35 search, summed over the numbers of nodes searched."""
    return sum(c[count] for c in _searches()["question_3_35"].values())


def finite_beyond_tables(rank: int) -> int:
    """Finite graphs of this rank that are in none of the printed tables."""
    return _searches()["finite_beyond_tables"][str(rank)]


def simply_laced_beyond_tables(rank: int) -> int:
    """Finite simply-laced graphs of this rank that are in none of the printed tables."""
    return _searches()["simply_laced_beyond_tables"][str(rank)]


def main() -> None:
    for fact in (version, lean_version, modules, challenge_theorems, headline_theorems,
                 headline_lines, registry_entries, scenes, statements):
        print(f"{fact.__name__:20} {fact()}")
    print(f"{'corrected':20} {items('corrected')}")
    print(f"{'weaker':20} {items('weaker')}")
    print(verification_table())


if __name__ == "__main__":
    main()
