"""Tests for the statement-extraction pipeline in original/extraction (#75-#79, #81-#83)."""

from __future__ import annotations

import csv
import importlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
CODE = ROOT / "original" / "extraction"
DATA = CODE / "data"
CSV_PATH = ROOT / "original" / "mixed_sign_coxeter_statements.csv"


def _run(script: str, work: Path, csv_out: Path | None = None) -> subprocess.CompletedProcess:
    env = dict(os.environ, EXTRACT_WORK=str(work))
    if csv_out is not None:
        env["EXTRACT_CSV"] = str(csv_out)
    return subprocess.run([sys.executable, script], cwd=CODE, env=env,
                          capture_output=True, text=True)


@pytest.fixture
def work(tmp_path):
    w = tmp_path / "data"
    shutil.copytree(DATA, w, ignore=shutil.ignore_patterns("chunks"))
    return w


def _load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def _item(arr, number):
    return next(x for x in arr if x["number"] == number)


def _import(name: str):
    sys.path.insert(0, str(CODE))
    try:
        return importlib.import_module(name)
    finally:
        sys.path.remove(str(CODE))


# --- fix_notation.py --------------------------------------------------------------


def test_fix_notation_runs_and_is_idempotent(work):
    # #75: it used to raise NameError before doing anything.
    res = _run("fix_notation.py", work)
    assert res.returncode == 0, res.stderr
    assert "leftovers: 0" in res.stdout
    for f in DATA.glob("clean_*.json"):
        assert (work / f.name).read_bytes() == f.read_bytes(), f.name


def test_fix_notation_stray_brackets(work):
    # #83: any number of signs, and a ']' that closes an open '[' is kept.
    path = work / "clean_ch3b.json"
    arr = _load(path)
    it = _item(arr, "3.21")
    it["notes"] = "A_3(+, +, -)] and A_5(-, +, +, +, +)] and [A_2(+, -)] and A_{10}(+, -)]"
    path.write_text(json.dumps(arr, indent=1, ensure_ascii=False), encoding="utf-8")
    assert _run("fix_notation.py", work).returncode == 0
    notes = _item(_load(path), "3.21")["notes"]
    assert notes == "A_3(+, +, -) and A_5(-, +, +, +, +) and [A_2(+, -)] and A_{10}(+, -)"


def test_fix_notation_2_43_trim_is_recorded(work):
    # #79: dropping the Theorem 1.4 sentence keeps the dropped text in one consistent note.
    path = work / "clean_ch2b.json"
    arr = _load(path)
    it = _item(arr, "2.43")
    it["statement"] += (" Theorem 1.4, which states that if \\Gamma is a bipartite reflection"
                        " diagram then (W, S, B(\\Gamma)) is conjugate to (W, S, B(\\Gamma_{-}))"
                        " by an element of \\mathcal{O}.")
    it["notes"] = ""
    path.write_text(json.dumps(arr, indent=1, ensure_ascii=False), encoding="utf-8")
    assert _run("fix_notation.py", work).returncode == 0
    it = _item(_load(path), "2.43")
    assert it["statement"].endswith("negating all the node weights in \\Gamma.")
    assert "kept as printed" not in it["notes"]
    assert "Dropped text:" in it["notes"] and "Theorem 1.4, which states that" in it["notes"]
    assert it == _item(_load(DATA / "clean_ch2b.json"), "2.43")


# --- prep_chunks.py ---------------------------------------------------------------


def test_prep_chunks_proof_of_header_does_not_leak_number():
    # #76: 'Proof of Theorem 1.1. Note that' used to give the body '1. Note that'.
    prep = _import("prep_chunks").prep
    raw = {it["number"]: it for it in _load(DATA / "items_raw.json")}
    bodies = {n: prep(raw[n])["proofs"][0]["body"] for n in ("1.1", "1.2", "1.3", "1.4", "1.6")}
    assert bodies["1.1"].startswith("Note that U =")
    assert bodies["1.2"].startswith("To obtain a family")
    assert bodies["1.3"].startswith("By Theorem 3.9")
    assert bodies["1.4"].startswith("We will use")
    assert bodies["1.6"].startswith("First the bilinear form")


# --- assemble_csv.py --------------------------------------------------------------


def test_assemble_csv_reproduces_committed_csv(work, tmp_path):
    out = tmp_path / "out.csv"
    res = _run("assemble_csv.py", work, out)
    assert res.returncode == 0, res.stdout + res.stderr
    assert out.read_bytes() == CSV_PATH.read_bytes()


@pytest.mark.parametrize(
    "number, change, message",
    [
        ("3.1", {"section": "9.9"}, "unknown section '9.9'"),
        ("3.2", {"section": None}, "unknown section None"),
        ("1.1", {"proof": ""}, "empty proof"),
    ],
)
def test_assemble_csv_fails_and_does_not_write(work, tmp_path, number, change, message):
    # #78: a failing QA exits non-zero and leaves no CSV behind.
    fname = {"1": "clean_ch1.json", "3": "clean_ch3a.json"}[number[0]]
    arr = _load(work / fname)
    _item(arr, number).update(change)
    (work / fname).write_text(json.dumps(arr, indent=1, ensure_ascii=False), encoding="utf-8")
    out = tmp_path / "out.csv"
    res = _run("assemble_csv.py", work, out)
    assert res.returncode != 0
    assert message in res.stdout
    assert not out.exists() and not Path(str(out) + ".tmp").exists()


def test_assemble_csv_rejects_duplicate_rows(work, tmp_path):
    arr = _load(work / "clean_ch2a.json")
    arr.append(dict(_item(arr, "2.1")))
    (work / "clean_ch2a.json").write_text(json.dumps(arr, indent=1, ensure_ascii=False), encoding="utf-8")
    out = tmp_path / "out.csv"
    res = _run("assemble_csv.py", work, out)
    assert res.returncode != 0 and "2.1: duplicate" in res.stdout
    assert not out.exists()


def test_assemble_csv_flags_unreviewed_proof_tail(work, tmp_path):
    # #77: a tail that continues the argument has to be reviewed by hand.
    arr = _load(work / "items_raw.json")
    _item(arr, "2.38")["proofs"].append({"header": "Proof.", "lines": [], "page": 18, "of": None,
                                         "tail": ["Alternatively, one can argue directly."]})
    (work / "items_raw.json").write_text(json.dumps(arr, indent=1), encoding="utf-8")
    res = _run("assemble_csv.py", work, tmp_path / "out.csv")
    assert res.returncode != 0 and "2.38: text after the tombstone" in res.stdout


def test_lemma_3_21_keeps_its_second_argument():
    with CSV_PATH.open(newline="", encoding="utf-8") as f:
        row = next(r for r in csv.DictReader(f) if r["number"] == "3.21")
    assert "Alternatively, since (s_1 s_2 s_3)^4 = 1" in row["proof"]
    assert row["proof"].endswith("each of the 21 possible deletions does not result in equality.")


# --- audit_notation.py ------------------------------------------------------------


def test_audit_notation_counts_standalone_o(work):
    # #81: the standalone-O loop used to discard its matches.
    res = _run("audit_notation.py", work)
    assert res.returncode == 0
    assert "STANDALONE_O" in res.stdout.split("plain O occurrences")[0]


# --- slice_items.py (state machine, no PDF needed) --------------------------------


def _ln(text, kind="text", font="CMR12", page=10, **extra):
    d = {"text": text, "spans": [(font, text)], "kind": kind, "printed": page, "pdf_page": page + 11}
    d.update(extra)
    return d


def _header(number, first="Statement.", typ="Theorem"):
    return _ln(f"{typ} {number}. {first}", kind="item",
               item={"type": typ, "number": number, "title": "", "first": first})


def _proof(text="Proof.", of=None):
    return _ln(text, kind="proof_header", proof_of=of)


@pytest.fixture(scope="module")
def slicer():
    return _import("slice_items")


def test_slice_bare_proof_after_restated_header(slicer):
    # #82 item 1: the proof used to be dropped.
    lines = [_header("1.1"), _ln("Intro."), _header("2.1", typ="Definition"),
             _header("1.1"), _proof(), _ln("Argument. ■")]
    items, warnings = slicer.walk(lines)
    p = next(i for i in items if i["number"] == "1.1")["proofs"]
    assert len(p) == 1 and p[0]["lines"] == ["Argument. "] and p[0]["closed"]


def test_slice_unclosed_proof_is_reported(slicer):
    lines = [_header("1.1"), _proof(), _ln("Argument without an end"), _header("1.2")]
    items, warnings = slicer.walk(lines)
    assert any("1.1: proof on page 10 ends without a tombstone" in w for w in warnings)
    assert items[0]["proofs"][0]["closed"] is False


def test_slice_text_after_tombstone_goes_to_tail(slicer):
    lines = [_header("1.1"), _proof(), _ln("End of proof. ■ Next paragraph"), _ln("More.")]
    items, _ = slicer.walk(lines)
    p = items[0]["proofs"][0]
    assert p["lines"] == ["End of proof. "] and p["tail"] == [" Next paragraph", "More."]


def test_slice_tombstone_in_statement_keeps_text(slicer):
    lines = [_header("1.1"), _ln("Last statement line. ■")]
    items, warnings = slicer.walk(lines)
    assert items[0]["statement_lines"] == ["Statement.", "Last statement line. "]
    assert any("tombstone inside the statement" in w for w in warnings)


def test_slice_proof_header_without_item_is_reported(slicer):
    _, warnings = slicer.walk([_proof()])
    assert any("has no item" in w for w in warnings)


def test_slice_regexes(slicer):
    m = slicer.HEADER_RE.match("Theorem 2.38 (Howlett (1978)). Let f be")
    assert m and m.group(4) == "Howlett (1978)" and m.group(5) == "Let f be"
    m = slicer.SECTION_RE.match("3.1 Root systems of rank 2")
    assert m and m.group(4) == "Root systems of rank 2"
    assert slicer.SECTION_RE.match("2.5.2").group(3) == "2"


def test_slice_validate(slicer):
    items, _ = slicer.walk([_header("1.1")])
    problems = slicer.validate(items)
    assert any("expected 107 items" in p for p in problems)
    assert any("chapter 2: missing" in p for p in problems)
