"""Hand-kept published copies must match their sources (#36)."""

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def test_published_statement_csv_matches_source():
    src = ROOT / "original" / "mixed_sign_coxeter_statements_lean.csv"
    pub = ROOT / "docs" / "assets" / "mixed_sign_coxeter_statements_lean.csv"
    assert pub.read_bytes() == src.read_bytes(), f"copy {src} to {pub}"
