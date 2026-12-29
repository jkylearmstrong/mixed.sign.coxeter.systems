"""Step 1: cut every numbered statement out of a paper's PDF.

    python papers/pipeline/extract.py papers/valdivia-1006.4409 paper.pdf

Writes ``private/items_raw.json`` in the paper's folder: number, type, page, section, the raw
lines of the statement, and the numbered items its statement and proof cite. ``private/`` is not
in git, because the arXiv licence of these papers does not allow others to republish the text.

This is the dissertation's ``original/extraction/slice_items.py`` made independent of one
document. Both rely on Computer Modern fonts: headers are bold, theorem bodies are italic.
What differs between papers is in ``paper.yml``.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

import yaml

KINDS = ("Definition|Remark|Example|Proposition|Lemma|Corollary|Theorem|Conjecture|Question|"
         "Observation|Problem")
HEADER = re.compile(rf"^\s*({KINDS})\s+(\d+\.\d+)\b\s*(.*)$")
CITED = re.compile(rf"\b(?:{KINDS}|{KINDS.replace('|', 's|')}s)\s+(\d+\.\d+)")
PROOF = re.compile(rf"^\s*Proof\b(?:\s+of\s+(?:{KINDS})\s+(\d+\.\d+))?")
SECTION = re.compile(r"^\s*(\d+(?:\.\d+)?)\.?(?:\s+\D.*)?$")
ITALIC_KINDS = {"Theorem", "Lemma", "Proposition", "Corollary", "Question", "Observation", "Problem"}
LIGATURES = str.maketrans({"\ufb00": "ff", "\ufb01": "fi", "\ufb02": "fl", "\ufb03": "ffi", "\ufb04": "ffl"})


def read_lines(pdf: Path) -> list[dict]:
    import pymupdf

    out = []
    for page, content in enumerate(pymupdf.open(pdf), start=1):
        for block in content.get_text("dict", sort=False)["blocks"]:
            for line in block.get("lines", []):
                if line["dir"][0] < 0.9:  # the arXiv stamp in the margin is vertical
                    continue
                spans = [(s["font"], s["text"].translate(LIGATURES)) for s in line["spans"]]
                text = "".join(t for _, t in spans)
                page_number = (line["bbox"][1] > 600 and re.fullmatch(r"\s*\d{1,3}\s*", text)
                               and not spans[0][0].startswith("CMBX"))
                if not text.strip() or page_number:
                    continue
                out.append({"page": page, "text": text, "spans": spans})
    return out


def letters(line: dict, *fonts: str) -> int:
    return sum(sum(ch.isalpha() for ch in t) for f, t in line["spans"] if f.startswith(fonts))


def is_upright_prose(line: dict) -> bool:
    """A line of ordinary text: in an italic statement, the first one is past its end."""
    upright = letters(line, "CMR", "CMBX")
    return upright >= 10 and upright > letters(line, "CMTI", "CMMI")


def slice_items(lines: list[dict]) -> list[dict]:
    items: list[dict] = []
    by_number: dict[str, dict] = {}
    section, mode, item = None, None, None
    for line in lines:
        if re.match(r"\s*Figure \d+:", line["text"]):
            continue
        text, bold = line["text"], line["spans"][0][0].startswith("CMBX")
        if bold and text.strip() == "References":
            break
        proof = PROOF.match(text) if bold or line["spans"][0][0].startswith("CMTI") else None
        header = HEADER.match(text) if bold else None
        if header and header.group(2) not in by_number:
            item = {"number": header.group(2), "type": header.group(1), "page": line["page"],
                    "section": section, "lines": [header.group(3).lstrip(". ")], "text": header.group(3),
                    "end": "font" if header.group(1) in ITALIC_KINDS else "reader"}
            items.append(item)
            by_number[item["number"]] = item
            mode = "statement"
            continue
        if proof:
            item = by_number.get(proof.group(1), item)
            mode = "proof"
        elif bold and line["spans"][0][0].startswith("CMBX12") and SECTION.match(text):
            section, mode = SECTION.match(text).group(1), None
        if mode == "statement" and item["end"] == "font" and is_upright_prose(line):
            mode = None
        if mode == "statement":
            item["lines"].append(text)
        if mode in ("statement", "proof"):
            item["text"] += " " + text.strip()
        if mode == "proof" and any(box in text for box in "\u25a1\u25a0\u2737"):
            mode = None
    for it in items:
        cited = set(CITED.findall(it.pop("text"))) - {it["number"]}
        it["cites"] = sorted(cited & set(by_number), key=lambda n: [int(x) for x in n.split(".")])
    return items


def gaps(items: list[dict]) -> list[str]:
    """Numbers missing from a section's run 1, 2, 3, ... (statements share one counter)."""
    seen: dict[int, set[int]] = {}
    for it in items:
        a, b = map(int, it["number"].split("."))
        seen.setdefault(a, set()).add(b)
    return [f"{a}.{b}" for a, bs in seen.items() for b in range(1, max(bs) + 1) if b not in bs]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("paper", type=Path)
    parser.add_argument("pdf", type=Path)
    args = parser.parse_args()
    config = yaml.safe_load((args.paper / "paper.yml").read_text(encoding="utf-8"))
    items = slice_items(read_lines(args.pdf))
    private = args.paper / "private"
    private.mkdir(exist_ok=True)
    (private / "items_raw.json").write_text(json.dumps(items, indent=1, ensure_ascii=False), encoding="utf-8")
    missing, count = gaps(items), len(items)
    print(f"{count} numbered statements; {sum(i['end'] == 'font' for i in items)} ended by font; "
          f"gaps in the numbering: {missing or 'none'}")
    ok = not missing and count == config["statements"]
    if not ok:
        print(f"expected {config['statements']} statements and no gaps", file=sys.stderr)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
