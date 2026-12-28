"""Pages show how to use the package, so they do not define functions of their own."""

import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PAGES = [ROOT / "README.qmd", ROOT / "docs" / "mixed_sign_coxeter.qmd",
         *sorted((ROOT / "website").glob("*.qmd"))]
APPS = {"explorer.qmd"}  # a Shiny app is made of callbacks


@pytest.mark.parametrize("page", [p for p in PAGES if p.name not in APPS], ids=lambda p: p.name)
def test_page_defines_no_functions(page):
    cells = re.findall(r"(?ms)^```\{python\}\n(.*?)^```", page.read_text(encoding="utf-8"))
    found = [m for cell in cells for m in re.findall(r"(?m)^\s*(?:def|class)\s+(\w+)", cell)]
    assert not found, f"move {found} into mixed_sign_coxeter (or website/_site_helpers.py)"
