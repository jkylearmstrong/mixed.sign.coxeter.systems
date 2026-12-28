"""Counts and versions on the pages are computed, never typed.

``scripts/maintenance/project_facts.py`` computes them. If a check here fails, use a fact in the page
instead of the number, or refresh the file that the message names.
"""

import json
import os
import re
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts" / "maintenance"))

import project_facts as facts  # noqa: E402
import record_verification_run as record  # noqa: E402
import search_results  # noqa: E402

SLOW = os.environ.get("MSC_SLOW") == "1"

PAGES = [ROOT / "README.qmd", ROOT / "docs" / "mixed_sign_coxeter.qmd",
         *sorted((ROOT / "website").glob("*.qmd"))]
PLAIN = [ROOT / "CONTRIBUTING.md", ROOT / "README.pypi.md", ROOT / "slides" / "SCRIPT.md"]

_NUMBER = r"(?<![\w.,/-])(?:\d[\d,]*|(?:thirteen|twenty|thirty)\w*)"
_COUNTED = (r"modules|theorems|scenes?|registry entries|numbered (?:statements|items)|"
            r"statements|items|declarations")
TYPED_COUNT = re.compile(rf"{_NUMBER}[ -](?:[\w`*-]+[ -]){{0,3}}?(?:{_COUNTED})\b", re.IGNORECASE)


def _prose(path):
    """The text of a page without code blocks, generated blocks, comments and inline code."""
    text = path.read_text(encoding="utf-8")
    text = re.sub(r"(?s)<!-- BEGIN .*?<!-- END .*?-->", "", text)
    text = re.sub(r"(?ms)^(`{3,})(?!\{mermaid\}).*?^\1\s*$", "", text)
    text = re.sub(r"`\{python\}[^`]*`", "", text)
    return text.replace("Lean 4 ", "Lean ")


def _typed_numbers(text):
    searched = [facts.question_3_35(k) for k in ("graphs", "mixed")]
    literals = [facts.lean_version(), *(f"{n:,}" for n in searched), *map(str, searched)]
    found = [m.group(0) for m in TYPED_COUNT.finditer(text)]
    return found + [x for x in literals if re.search(rf"(?<![\d.,]){re.escape(x)}(?![\d,])", text)]


@pytest.mark.parametrize("page", PAGES + PLAIN, ids=lambda p: p.name)
def test_page_types_no_counts_or_versions(page):
    typed = _typed_numbers(_prose(page))
    assert not typed, f"{page.name}: compute {typed} with scripts/maintenance/project_facts.py"


@pytest.mark.parametrize("text", [
    "certifies that the 113 human-readable statements in", "28 sorry-free modules",
    "183 challenge theorems", "11-scene Manim", "all 107 numbered items",
    "Lean `v4.35.0` and Mathlib".replace("4.35.0", facts.lean_version()),
])
def test_the_check_finds_typed_numbers(text):
    assert _typed_numbers(text)


def test_readme_md_is_rendered_from_the_current_facts():
    """README.md is README.qmd with today's values. Fix: ``quarto render README.qmd``."""
    source = (ROOT / "README.qmd").read_text(encoding="utf-8")
    setup = re.search(r"(?ms)^```\{python\}\n(.*?)^```", source)[1]
    setup = setup.replace("from IPython.display import Markdown as md", "md = str")
    names = {}
    cwd = os.getcwd()
    try:
        os.chdir(ROOT)
        exec(setup, names)  # noqa: S102 - the README's own setup cell
    finally:
        os.chdir(cwd)

    def value(match):
        return str(eval(match.group(1), names))  # noqa: S307 - the README's own expressions

    def words(text):
        return " ".join(re.findall(r"[^\W_]+", text))

    rendered = words((ROOT / "README.md").read_text(encoding="utf-8"))
    lines = [line for line in source.splitlines() if "`{python}" in line]
    assert lines
    stale = [line[:60] for line in lines
             if words(re.sub(r"`\{python\} ([^`]*)`", value, line)) not in rendered]
    assert not stale, f"run `quarto render README.qmd`: {stale}"


def test_script_lists_the_scenes_in_order():
    deck = (ROOT / "slides" / "dissertation_deck.py").read_text(encoding="utf-8")
    order = re.search(r"(?ms)^SCENE_ORDER\b.*?= \((.*?)^\)", deck)[1]
    script = (ROOT / "slides" / "SCRIPT.md").read_text(encoding="utf-8")
    listed = re.findall(r"(?m)^\d+\. `(\w+Scene)`", script)
    assert listed == re.findall(r"\w+Scene\b", order)
    assert facts.scenes() == len(listed)


# ---------------------------------------------------------------- kernel checks


def test_parse_log_of_a_killed_check():
    log = ("Lean default kernel accepts the solution\nLean paranoid kernel accepts the solution\n"
           "checked 431446 declarations\nlean4lean kernel accepts the solution\n"
           "Running nanoda kernel on solution\n##[error]Process completed with exit code 143.\n")
    assert record.parse_log(log) == {
        "accepted": ["Lean", "leanchecker-paranoid", "lean4lean"], "declarations": 431446}


def test_verification_runs_are_well_formed():
    runs = facts.verification_runs()
    tags = [tuple(map(int, r["tag"][1:].split("."))) for r in runs]
    assert tags == sorted(set(tags))
    known = set(record.KERNELS.values())
    for run in runs:
        for step in ("comparator", "closure"):
            if step in run:
                assert run[step]["accepted"], run["tag"]
                assert set(run[step]["accepted"]) <= known
    # nanoda, con-leche and con-ron are never given a verdict by accident.
    assert all("nanoda" not in r["closure"]["accepted"] for r in runs if "closure" in r)


# ---------------------------------------------------------------- searches


RESULTS = json.loads(search_results.RESULTS.read_text(encoding="utf-8"))


def _slow(n, limit):
    return pytest.param(n, marks=pytest.mark.skipif(not SLOW and n > limit,
                                                    reason="slow; set MSC_SLOW=1"))


@pytest.mark.parametrize("n", [_slow(n, 5) for n in search_results.QUESTION_3_35_NODES])
def test_recorded_question_3_35_counts(n):
    assert RESULTS["question_3_35"][str(n)] == search_results.question_3_35(n)


@pytest.mark.parametrize("rank", search_results.FINITE_RANKS)
def test_recorded_finite_graph_counts(rank):
    assert RESULTS["finite_beyond_tables"][str(rank)] == search_results.finite_beyond_tables(rank)


@pytest.mark.parametrize("rank", [_slow(r, 5) for r in search_results.SIMPLY_LACED_RANKS])
def test_recorded_simply_laced_counts(rank):
    recorded = RESULTS["simply_laced_beyond_tables"][str(rank)]
    assert recorded == search_results.simply_laced_beyond_tables(rank)


@pytest.mark.parametrize("name, columns", [
    ("verifications.md", ("graphs", "nonconstant", "bipartite", "bipartite_not_min",
                          "bipartite_is_max", "mixed", "sign_sorted_attains_min")),
    ("open-questions-notes.md", ("nonconstant", "mixed", "sign_sorted_attains_min",
                                 "bipartite_mixed", "bipartite_not_min", "bipartite_is_max")),
])
def test_tables_in_the_notes_match_the_searches(name, columns):
    """These notes are plain Markdown, so their tables are checked instead of computed."""
    text = (ROOT / "notes" / name).read_text(encoding="utf-8")
    for n, counts in RESULTS["question_3_35"].items():
        row = [str(counts[c]) for c in columns]
        rows = [[c.strip().replace(",", "") for c in line.strip("| ").split("|")]
                for line in text.splitlines() if re.match(rf"\| {n} \|", line)]
        assert [n, *row] in rows, f"{name}: the row for {n} nodes should be {row}"
