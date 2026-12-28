"""The website publishes a copy of the statement CSV, made at render time (#36)."""

import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def test_statement_csv_is_published_from_its_source():
    spec = importlib.util.spec_from_file_location("sync_assets", ROOT / "website" / "_sync_assets.py")
    sync_assets = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync_assets)
    name = "mixed_sign_coxeter_statements_lean.csv"
    source = ROOT / "original" / name
    assert source.exists()
    assert (source, sync_assets.TARGET / name) in sync_assets.EXTRA_FILES
