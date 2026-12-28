"""Shared paths for the extraction pipeline.

Defaults are relative to this folder, so the pipeline runs from a clone of the
repository. Override them with environment variables:

- ``DISSERTATION_PDF``: the dissertation PDF (FSU_migr_etd-4697.pdf). Only Step 1 needs it.
- ``EXTRACT_WORK``: working folder for the JSON files (default: ``data/``, the committed copies).
- ``EXTRACT_CSV``: output CSV (default: ``../mixed_sign_coxeter_statements.csv``).
"""

import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
PDF = Path(os.environ.get("DISSERTATION_PDF", HERE / "FSU_migr_etd-4697.pdf"))
WORK = Path(os.environ.get("EXTRACT_WORK", HERE / "data"))
CHUNKS = WORK / "chunks"
OUT_CSV = Path(os.environ.get("EXTRACT_CSV", HERE.parent / "mixed_sign_coxeter_statements.csv"))
