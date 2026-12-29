"""The audit must catch a changed transcription, and committed outputs must be up to date."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest
import yaml
from audit import audit_item
from extract import gaps, slice_items
from index import Index, lean_declarations

PAPERS = Path(__file__).resolve().parents[1]
RAW = {"end": "font", "lines": ["Every admissible sur-", "face is not a sphere, and x", "2 holds only for well-", "known maps."]}
GOOD = "Every admissible surface is not a sphere, and $x^2$ holds only for well-known maps."


def test_audit_accepts_a_faithful_transcription():
    assert audit_item(RAW, GOOD) == ([], 0)


@pytest.mark.parametrize("old, new", [
    ("is not a", "is a"), ("only ", ""), ("admissible ", ""), ("sphere", "torus"),
    (" holds only for well-known maps", ""), ("maps", "maps without boundary"),
])
def test_audit_catches_changes(old, new):
    assert audit_item(RAW, GOOD.replace(old, new))[0]


def test_audit_does_not_check_formulas():
    """A known limit: a wrong exponent passes, so formulas need a second reading."""
    assert audit_item(RAW, GOOD.replace("x^2", "x^3")) == ([], 0)


def line(text, font="CMR10", page=1):
    return {"page": page, "text": text, "spans": [(font, text)]}


def test_slicing_ends_an_italic_statement_at_upright_prose():
    lines = [line("Lemma 1.1. Every map", "CMBX10"), line("has a fixed point.", "CMTI10"),
             line("We now explain why this is true."), line("Proof. By Lemma", "CMTI10"), line("1.2 it follows."),
             line("Lemma 1.3 Another one", "CMBX10")]
    items = slice_items(lines)
    assert items[0]["lines"] == ["Every map", "has a fixed point."]
    assert gaps(items) == ["1.2"]


@pytest.mark.parametrize("paper", sorted(p.parent for p in PAPERS.glob("*/links.yml")), ids=lambda p: p.name)
def test_committed_outputs_are_up_to_date(paper):
    run = subprocess.run([sys.executable, str(PAPERS / "pipeline" / "build.py"), str(paper), "--check"],
                         capture_output=True, text=True)
    assert run.returncode == 0, run.stderr


def test_joined_network_is_up_to_date():
    run = subprocess.run([sys.executable, str(PAPERS / "pipeline" / "join.py"), "--check"], capture_output=True, text=True)
    assert run.returncode == 0, run.stderr


def test_index_by_author_is_up_to_date():
    """Fails for a statement, Lean declaration or Python function without a source."""
    run = subprocess.run([sys.executable, str(PAPERS / "pipeline" / "index.py"), "--check"], capture_output=True, text=True)
    assert run.returncode == 0, run.stderr


def test_index_reports_a_missing_or_unknown_source():
    index = Index()
    del index.data["lean"]["MixedSignCoxeter.SignBlocks"]
    index.data["python"]["mixed_sign_coxeter.mirrors"] = ["nobody"]
    index.data["python"]["mixed_sign_coxeter.plotting"] = []
    index.links["hironaka"]["2.7"]["lean"] = ["HironakaCoxeter.no_such_lemma"]
    index.build()
    text = "\n".join(index.problems)
    for part in ("SignBlocks.lean): its module has no entry", "unknown work 'nobody'", "plotting.py): no source", "no_such_lemma"):
        assert part in text


def test_index_covers_every_compiled_declaration():
    """The names read from the source files agree with the names in the compiled libraries."""
    names = {e["name"] for e in json.loads((PAPERS / "authors.json").read_text(encoding="utf-8"))}
    graph = json.loads((PAPERS / "joined" / "graph.json").read_text(encoding="utf-8"))
    compiled = {n["id"].removeprefix("lean:") for n in graph["nodes"] if n["layer"] == "lean"}
    # Lean also makes fields of structures, `congr_simp` lemmas and derived instances (`instReprSign`).
    left = {n for n in compiled - names if n.rsplit(".", 1)[0] not in names and not n.endswith(".congr_simp")}
    assert all(".inst" in n for n in left), sorted(left)


def test_lean_names_follow_namespaces(tmp_path):
    file = tmp_path / "A.lean"
    file.write_text("namespace A\n/- theorem no : x -/\nsection\n@[simp] lemma one : x\nend\nnamespace B\n"
                    "noncomputable def two (n) := n\nend B\ntheorem _root_.C.three : x\nend A\n", encoding="utf-8")
    assert lean_declarations(file) == [("lemma", "A.one"), ("def", "A.B.two"), ("theorem", "C.three")]


def test_open_points_for_the_authors_stay_out_of_git():
    """Questions about a paper go to `private/questions.yml` until the project's owner has reviewed them."""
    for path in PAPERS.glob("*/links.yml"):
        assert not [n for n, link in yaml.safe_load(path.read_text(encoding="utf-8")).items() if "question" in link]
