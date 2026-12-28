"""Tests for scripts/maintenance/audit_statement_extraction.py (CSV vs raw dissertation text)."""

from __future__ import annotations

import csv
import importlib.util
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def _load():
    name = "audit_statement_extraction"
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / "maintenance" / f"{name}.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


audit = _load()


def test_csv_matches_dissertation_text():
    assert audit.audit() == []


def test_corollary_1_3_proof_is_kept_as_printed():
    # The printed proof of Corollary 1.3 says "does not satisfy" and cites "1.6"; both are
    # dissertation typos (see notes/review-v0.0.1.md) and the CSV keeps them as printed.
    with audit.PLAIN.open(newline="", encoding="utf-8") as f:
        row = next(r for r in csv.DictReader(f) if r["number"] == "1.3")
    assert row["statement"] == ("There exists an infinite family of mixed-sign Coxeter systems "
                                "which are not conjugate to a classical Coxeter system.")
    assert "if and only if it does not satisfy the Deletion Property" in row["proof"]


def _rewrite(path: Path, number: str, column: str, old: str, new: str) -> None:
    with path.open(newline="", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        fields, rows = reader.fieldnames, list(reader)
    for r in rows:
        if r["number"] == number:
            assert old in r[column]
            r[column] = r[column].replace(old, new, 1)
    with path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def test_audit_catches_a_dropped_negation(tmp_path, monkeypatch):
    plain, linked = tmp_path / "plain.csv", tmp_path / "linked.csv"
    shutil.copy(audit.PLAIN, plain)
    shutil.copy(audit.LINKED, linked)
    for p in (plain, linked):
        _rewrite(p, "1.3", "proof", "does not satisfy", "does satisfy")
    monkeypatch.setattr(audit, "PLAIN", plain)
    monkeypatch.setattr(audit, "LINKED", linked)
    problems = audit.audit()
    assert any(p.startswith("1.3: proof negations") for p in problems)


def test_audit_catches_csv_copies_drifting_apart(tmp_path, monkeypatch):
    linked = tmp_path / "linked.csv"
    shutil.copy(audit.LINKED, linked)
    _rewrite(linked, "2.1", "statement", " ", "  ")
    monkeypatch.setattr(audit, "LINKED", linked)
    assert any("differs between the plain and Lean-linked CSV" in p for p in audit.audit())


def test_assemble_csv_reproduces_committed_csv(tmp_path):
    import os
    import subprocess

    out = tmp_path / "statements.csv"
    env = dict(os.environ, EXTRACT_CSV=str(out))
    subprocess.run([sys.executable, "assemble_csv.py"], cwd=ROOT / "original" / "extraction",
                   env=env, check=True, capture_output=True)
    assert out.read_bytes() == audit.PLAIN.read_bytes()
