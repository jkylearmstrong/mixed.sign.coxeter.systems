"""The Lean excerpts in ``valdivia/penner-bridge.qmd`` must match ``Penner.lean``.

The page shows the proofs with Quarto annotation markers (``-- <1>``). With the markers
removed, every paragraph of every ``lean`` block has to appear verbatim in the module, so
the page cannot drift from the code that ``lake build`` checks.
"""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAGE = ROOT / "valdivia" / "penner-bridge.qmd"
MODULE = ROOT / "lean" / "Bridges" / "Penner.lean"

MARKER = re.compile(r"\s+-- <\d+>$")


def lean_blocks(text: str) -> list[str]:
    return re.findall(r"^```lean\n(.*?)^```", text, re.S | re.M)


def test_module_has_no_sorry_or_axiom():
    code = re.sub(r"/-.*?-/|--[^\n]*", "", MODULE.read_text(encoding="utf-8"), flags=re.S)
    assert not re.search(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*axiom\s", code, re.M)


def test_page_has_lean_blocks():
    assert len(lean_blocks(PAGE.read_text(encoding="utf-8"))) >= 4


def test_lean_excerpts_match_module():
    module = MODULE.read_text(encoding="utf-8")
    for block in lean_blocks(PAGE.read_text(encoding="utf-8")):
        lines = [MARKER.sub("", line) for line in block.splitlines()]
        for paragraph in "\n".join(lines).split("\n\n"):
            assert paragraph.strip() in module, f"not in Penner.lean:\n{paragraph}"
