"""data/fidelity.yml covers the 107 statements and agrees with the statement index."""

import csv
import importlib.util
import re
import sys
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "website"))

spec = importlib.util.spec_from_file_location("_site_helpers", ROOT / "website" / "_site_helpers.py")
site = importlib.util.module_from_spec(spec)
spec.loader.exec_module(site)

FIDELITY = yaml.safe_load((ROOT / "data" / "fidelity.yml").read_text(encoding="utf-8"))
with (ROOT / "original" / "mixed_sign_coxeter_statements_lean.csv").open(
        newline="", encoding="utf-8") as f:
    ROWS = {row["number"]: row for row in csv.DictReader(f)}
STATEMENTS = FIDELITY["statements"]


def test_every_statement_has_one_entry_in_order():
    assert list(STATEMENTS) == list(ROWS)
    keys = re.findall(r'(?m)^  "(\d+\.\d+)":', (ROOT / "data" / "fidelity.yml").read_text(
        encoding="utf-8"))
    assert len(keys) == len(set(keys)) == len(ROWS)


@pytest.mark.parametrize("number", list(ROWS))
def test_entry_is_consistent_with_the_index(number):
    entry, row = STATEMENTS[number], ROWS[number]
    assert set(entry) <= {"verdict", "note", "missing", "python"}
    verdict = entry["verdict"]
    assert verdict in site.FIDELITY_VERDICTS
    if verdict != "same":
        assert entry.get("note"), "say what differs"
    if verdict == "weaker":
        assert entry.get("missing"), "say what Lean does not prove"
    # The two files must tell the same story.
    assert (verdict == "corrected") == (row["lean_status"] == "Verified (corrected statement)")
    assert (verdict == "prose") == (row["lean_status"] == "Prose / notation")
    assert (verdict == "question") == (row["lean_status"] == "Addressed (counterexample)")
    has_lean = bool(row["lean_symbol"].strip())
    assert has_lean == (verdict not in {"prose", "python"})
    if verdict == "python":
        assert entry.get("python")


def test_lean_and_python_names_exist():
    """Every name on the page resolves, including those in the notes."""
    for row in ROWS.values():
        site.fidelity_lean_cell(row)
    for entry in [*STATEMENTS.values(), *FIDELITY["appendices"]]:
        if entry.get("python"):
            site.python_anchor(entry["python"])
        for name in re.findall(r"\b[a-z]\w*_\w{4,}\b", entry.get("note", "")):
            site.lean_anchor(name)
    for entry in FIDELITY["appendices"]:
        assert ("lean" in entry) != (entry["verdict"] == "python")
        if "lean" in entry:
            site.lean_anchor(entry["lean"])


def test_definitions_show_their_lean_source():
    declared = {}
    for path in (ROOT / "lean" / "MixedSignCoxeter").glob("*.lean"):
        for name in re.findall(r"(?m)^(?:noncomputable )?(?:def|structure) ([\w.]+)",
                               path.read_text(encoding="utf-8")):
            declared.setdefault(name.split(".")[-1], set()).add(path.name)
    for d in FIDELITY["definitions"]:
        # An ambiguous name must say which module it means.
        modules = declared[d["lean"].split(".")[-1]]
        assert len(modules) == 1 or d.get("file") in modules, (d["lean"], modules)
        assert ROWS[d["number"]]["type"] in {"Definition", "Proposition"}
        assert d["lean"].split(".")[-1] in site.lean_source(
            d["lean"], d.get("file", ""))
        if d.get("agrees"):
            site.lean_anchor(d["agrees"])
