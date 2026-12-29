"""The Lean excerpts on the annotated pages must match the Lean sources.

The pages show the proofs with Quarto annotation markers (``-- <1>``). With the markers
removed, every paragraph of every ``lean`` block has to appear verbatim in one of the Lean
files listed for that page, so a page cannot drift from the code that ``lake build`` checks.
"""

from __future__ import annotations

import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
MODULES = sorted((LEAN / "Bridges").glob("*.lean"))
SOURCES = {
    "valdivia/penner-bridge.qmd": ["Bridges/Penner.lean", "MixedSignCoxeter/TreeConjugacy.lean"],
    "website/lean-side-by-side.qmd": [
        "Bridges/SqrtTwo.lean",
        "MixedSignCoxeter/RankTwoRoots.lean",
        "MathlibDraft/Howlett.lean",
        "MathlibDraft/Bipartite.lean",
    ],
    "website/theorem-3-28.qmd": [
        "MixedSignCoxeter/CoxeterInterlacing.lean",
        "MixedSignCoxeter/CoxeterElementSpectrum.lean",
    ],
    "website/product-formula.qmd": ["MathlibDraft/ProductFormula.lean"],
    "website/hironaka-lemma-2-7.qmd": [
        "../papers/hironaka-1110.1013/lean/HironakaCoxeter/Model.lean",
        "../papers/hironaka-1110.1013/lean/HironakaCoxeter/Lemma27.lean",
    ],
    "website/valdivia-lemma-2-2.qmd": [
        "Bridges/Penner.lean",
        "../papers/valdivia-1006.4409/lean/ValdiviaPenner/Asymptotics.lean",
    ],
}

MARKER = re.compile(r"\s+-- <\d+>$")


def lean_blocks(page: str) -> list[str]:
    text = (ROOT / page).read_text(encoding="utf-8")
    return re.findall(r"^```lean\n(.*?)^```", text, re.S | re.M)


@pytest.mark.parametrize("module", MODULES, ids=lambda p: p.name)
def test_module_has_no_sorry_or_axiom(module):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", module.read_text(encoding="utf-8"), flags=re.S)
    assert not re.search(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*axiom\s", code, re.M)


def test_every_annotated_page_is_listed():
    pages = [*(ROOT / "website").glob("*.qmd"), *(ROOT / "valdivia").glob("*.qmd")]
    annotated = {p.relative_to(ROOT).as_posix() for p in pages
                 if "lean-annotations.lua" in p.read_text(encoding="utf-8")}
    assert annotated == set(SOURCES)


@pytest.mark.parametrize("page", SOURCES)
def test_lean_excerpts_match_sources(page):
    sources = "\n".join((LEAN / path).read_text(encoding="utf-8") for path in SOURCES[page])
    blocks = lean_blocks(page)
    assert len(blocks) >= 4
    for block in blocks:
        lines = [MARKER.sub("", line) for line in block.splitlines()]
        for paragraph in "\n".join(lines).split("\n\n"):
            assert paragraph.strip() in sources, f"not in the Lean sources:\n{paragraph}"
