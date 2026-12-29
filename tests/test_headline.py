"""``lean/Headline.lean`` is short, depends on Mathlib alone, and matches its solution.

``lake comparator --config comparator-headline.json`` checks the meaning and the proofs.
These checks need no Lean.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
sys.path.insert(0, str(ROOT / "website"))

import _site_helpers as site  # noqa: E402

HEADLINE = (LEAN / "Headline.lean").read_text(encoding="utf-8")
SOLUTION = (LEAN / "HeadlineSolution.lean").read_text(encoding="utf-8")
START = "/-! ## Reflection systems"
THEOREMS = "/-! ## The theorems -/"


def test_statement_file_imports_only_mathlib():
    assert re.findall(r"(?m)^(?:public )?import (.+)$", HEADLINE) == ["Mathlib"]


def test_statement_file_stays_within_the_registry_limits():
    """Palomar recommends at most 300 lines and 32 KiB for a challenge file."""
    assert len(HEADLINE.splitlines()) <= 300
    assert len(HEADLINE.encode("utf-8")) <= 32 * 1024


def test_solution_repeats_the_definitions():
    definitions = HEADLINE[HEADLINE.index(START):HEADLINE.index(THEOREMS)]
    assert definitions in SOLUTION


def test_solution_repeats_the_statements_with_proofs():
    pieces = HEADLINE[HEADLINE.index(THEOREMS):].split(":= by\n  sorry\n")
    position = 0
    for piece in pieces:
        found = SOLUTION.find(piece, position)
        assert found >= 0, f"not in HeadlineSolution.lean:\n{piece}"
        position = found + len(piece)


def test_config_lists_every_theorem():
    config = json.loads((LEAN / "comparator-headline.json").read_text(encoding="utf-8"))
    names = re.findall(r"(?m)^theorem (\w+)", HEADLINE)
    assert config["theorem_names"] == [f"Headline.{n}" for n in names]
    assert HEADLINE.count(":= by\n  sorry\n") == len(names)
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]


def test_page_finds_every_statement_and_its_printed_text():
    numbers = {r["number"]: r["type"].lower() for r in site.load_statements()}
    statements = site.headline_statements()
    assert len(statements) == HEADLINE.count("\ntheorem ")
    for name in statements:
        assert numbers[site.headline_number(name)] == name.split("_")[0]


def test_printed_text_is_the_transcribed_text():
    rows = {r["number"]: r["statement"] for r in site.load_statements()}
    printed = site.headline_printed()
    assert list(printed) == [site.headline_number(n) for n in site.headline_statements()]
    for number, text in printed.items():
        plain = re.sub(r"[$\s]", "", text)
        source = re.sub(r"\s", "", rows[number])
        cut = plain.removesuffix("[…]")
        assert source.startswith(cut) if cut != plain else source == plain, number


def test_solution_has_no_sorry():
    assert not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b",
                         re.sub(r"(?s)/-.*?-/", "", SOLUTION))
