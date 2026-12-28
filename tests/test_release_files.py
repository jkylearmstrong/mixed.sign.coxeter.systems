"""What goes to PyPI and Zenodo: the example on the PyPI page, and no dissertation text."""

import csv
import doctest
import re
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
STATEMENTS = ROOT / "original" / "mixed_sign_coxeter_statements.csv"

# Files may quote a statement or two (NOTICE allows short quotations with attribution).
MAX_QUOTED_RUNS = 100
BINARY = {".pdf", ".docx", ".png", ".mp4", ".woff", ".woff2"}


def _word_runs(text, length=12):
    words = re.sub(r"[^a-z]+", " ", re.sub(r"<[^>]+>", "", text).lower()).split()
    return {" ".join(words[i : i + length]) for i in range(len(words) - length + 1)}


def _archived_files():
    """Tracked files that ``git archive`` (and so GitHub's source zip) keeps."""
    try:
        files = subprocess.run(
            ["git", "ls-files", "-z"], cwd=ROOT, capture_output=True, check=True
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        pytest.skip("not a git checkout")
    attrs = subprocess.run(
        ["git", "check-attr", "-z", "--stdin", "export-ignore"],
        cwd=ROOT, input=files, capture_output=True, check=True,
    ).stdout.decode().split("\0")
    return [path for path, value in zip(attrs[::3], attrs[2::3]) if value != "set"]


def test_pypi_readme_example():
    result = doctest.testfile(str(ROOT / "README.pypi.md"), module_relative=False)
    assert result.attempted > 0
    assert result.failed == 0


def test_source_archive_leaves_out_the_dissertation_text():
    with STATEMENTS.open(newline="", encoding="utf-8") as f:
        quoted = set()
        for row in csv.DictReader(f):
            quoted |= _word_runs(row["statement"] + " . " + row["proof"])
    archived = _archived_files()
    assert "pyproject.toml" in archived
    offenders = {}
    for name in archived:
        path = ROOT / name
        if path.suffix in BINARY or not path.is_file():
            continue
        shared = len(_word_runs(path.read_text(encoding="utf-8", errors="ignore")) & quoted)
        if shared > MAX_QUOTED_RUNS:
            offenders[name] = shared
    assert offenders == {}, "add these to .gitattributes as export-ignore (see NOTICE)"
