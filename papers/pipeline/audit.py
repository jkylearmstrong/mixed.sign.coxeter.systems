"""Step 3: check a transcription against the text of the PDF.

    python papers/pipeline/audit.py papers/valdivia-1006.4409

Step 2, the transcription of ``items_raw.json`` into readable statements with LaTeX mathematics
(``private/statements.yml``), is done by a reader, here an AI, from the PDF pages. This script
checks that the reader changed no words:

* the prose words of the transcription are those of the PDF, in the same order;
* every negation ("not", "only", "none", ...) is there as often as in the PDF;
* where the fonts mark the end of the statement, the transcription ends there too. Where they do
  not (definitions, examples, remarks), the reader chose the end, and this is reported.

Mathematics is not checked: that needs a person or a second reading.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import yaml

NEGATIONS = {"not", "no", "none", "never", "cannot", "nor", "neither", "unless", "only", "except", "without"}
COMMAND = re.compile(r"\\[A-Za-z]+")
WORD = re.compile(r"[a-z]+(?:~[a-z]+)?")
# Function names and letters of formulas that PDF text shows as words.
FORMULA_WORDS = {"\\log": "log"}


def words(text: str) -> list[str]:
    text = COMMAND.sub(" ", re.sub(r"\$[^$]*\$", " ", text))
    return [w for w in WORD.findall(text.lower().replace("-", " ")) if len(w) >= 4 or w in NEGATIONS]


def join(lines: list[str]) -> str:
    """Join lines, marking a hyphen at a line end: ``sur-`` + ``face`` becomes ``sur~face``."""
    out = ""
    for line in lines:
        line = line.strip()
        out = out[:-1] + "~" + line if re.search(r"[a-z]-$", out) else f"{out} {line}"
    return out


def same(raw: str, mine: str, following: str | None) -> int:
    """How many transcribed words the raw word covers (0 if it does not match)."""
    parts = raw.split("~")
    if "".join(parts) == mine:
        return 1
    if len(parts) == 2 and parts[1] == mine and len(parts[0]) < 4 and parts[0] not in NEGATIONS:
        return 1  # "non-" at a line end: words this short are not compared
    return 2 if len(parts) == 2 and parts[0] == mine and parts[1] == following else 0


def audit_item(raw: dict, text: str) -> tuple[list[str], int]:
    """Problems, and the number of raw prose words after the end of the transcription."""
    mine, theirs = words(text), words(join(raw["lines"]))
    problems, i, j = [], 0, 0
    while i < len(mine):
        if j == len(theirs):
            problems.append(f"words not in the PDF: {mine[i:i + 6]}")
            break
        step = same(theirs[j], mine[i], mine[i + 1] if i + 1 < len(mine) else None)
        if step:
            i, j = i + step, j + 1
        elif re.fullmatch(r"[a-z]{4,8}", theirs[j]) and theirs[j] in raw.get("formula_words", []):
            j += 1
        else:
            problems.append(f"word {i + 1}: transcription has {mine[i]!r}, the PDF {theirs[j]!r}")
            break
    while j < len(theirs) and theirs[j] in raw.get("formula_words", []):
        j += 1
    left = len(theirs) - j
    if raw["end"] == "font" and left and not problems:
        problems.append(f"the PDF statement goes on: {theirs[j:j + 6]}")
    return problems, left


def audit(paper: Path) -> tuple[list[str], list[str]]:
    for name, how in (("items_raw.json", "run extract.py on the paper's PDF first"),
                      ("statements.yml", "write it from the PDF first (step 2); the papers' text is not in git")):
        if not (paper / "private" / name).exists():
            raise SystemExit(f"{paper / 'private' / name} is missing: {how}")
    raw = json.loads((paper / "private" / "items_raw.json").read_text(encoding="utf-8"))
    mine = yaml.safe_load((paper / "private" / "statements.yml").read_text(encoding="utf-8"))
    problems, notes = [], []
    if [i["number"] for i in raw] != list(mine):
        problems.append("the transcription and the PDF do not have the same numbered statements")
    for item in raw:
        entry = mine.get(item["number"])
        if entry is None:
            continue
        item["formula_words"] = entry.get("formula_words", [])
        found, left = audit_item(item, entry["text"])
        problems += [f"{item['number']}: {p}" for p in found]
        if item["end"] == "reader" and left:
            notes.append(f"{item['number']} ({item['type']}): the reader ended it {left} words before the PDF region ends")
    return problems, notes


def main() -> int:
    paper = Path(sys.argv[1])
    problems, notes = audit(paper)
    for line in notes:
        print("note:", line)
    for line in problems:
        print("PROBLEM:", line, file=sys.stderr)
    if not problems:
        print("every transcribed statement has the PDF's words, in order")
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
