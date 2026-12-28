"""Check the 107-statement CSV against the raw dissertation text it was transcribed from.

The extraction pipeline (``original/extraction/``) slices the dissertation PDF into
``original/extraction/data/items_raw.json`` (raw text, one item per numbered statement)
and then transcribes each item into LaTeX-style text in
``original/mixed_sign_coxeter_statements.csv``.  The Lean-linked copy
``original/mixed_sign_coxeter_statements_lean.csv`` adds traceability columns.

Transcription rewrites the mathematics, so the two texts cannot be compared
character by character.  The *prose* must survive unchanged, though: typos are
kept as printed, and a dropped or added "not" changes the mathematics.  This
script checks, for every item:

1. the Lean-linked CSV has the same number/type/statement/page/section/proof as
   the plain CSV;
2. every prose word (4+ letters) of the CSV statement occurs in the raw
   statement, and the CSV statement has no negation word the raw text lacks;
3. the CSV proof and the raw proof have the same set of prose words and the same
   count of every negation word ("not", "only", "cannot", ...).

Words that are really mathematics (``ei``, ``sjsi``) are under 4 letters or are
skipped by the LaTeX-command filter, so they do not trigger false alarms.

Usage::

    python scripts/maintenance/audit_statement_extraction.py     # exit 1 and list rows on drift
"""

from __future__ import annotations

import csv
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RAW = ROOT / "original" / "extraction" / "data" / "items_raw.json"
PLAIN = ROOT / "original" / "mixed_sign_coxeter_statements.csv"
LINKED = ROOT / "original" / "mixed_sign_coxeter_statements_lean.csv"
SHARED = ("number", "type", "statement", "page", "section", "proof")
NEGATIONS = ("not", "no", "non", "never", "cannot", "nor", "neither", "unless", "only",
             "except", "without")
PROOF_HEADER = re.compile(r"^Proof(?: of [A-Z][a-z]+ \d+\.\d+)?\.\s*")


MATH_WORD = re.compile(r"(?:[seurwg][ijkst])+s?")   # s_i s_j, u_j e_j, s t s t s read as words
FIGURE_CAPTION = re.compile(r"^Figure \d+\.\d+:")
BREAK = "~"                                           # marks a hyphen at a PDF line end


def _join_lines(lines: list[str]) -> str:
    """Join PDF lines, mending words that were hyphenated only to break the line."""
    text = ""
    for line in lines:
        if FIGURE_CAPTION.match(line):
            continue                                    # captions are not transcribed
        if text.endswith("-"):
            text = text[:-1] + BREAK + line             # "mixed-|sign" or "propo-|sition": decided later
        else:
            text = f"{text} {line}" if text else line
    return text


def _tokens(text: str) -> list[str]:
    text = re.sub(r"\\[A-Za-z]+", " ", text)            # LaTeX commands
    return re.findall(r"[a-z~]+", text.lower().replace("-", " "))


def _prose(tokens: list[str], reference: set[str] | None = None) -> set[str]:
    """Prose words of ``tokens``.  A word broken at a line end (``propo~sition``) is
    read as one word if ``reference`` contains it joined, else as two (``mixed sign``)."""
    words: list[str] = []
    for t in tokens:
        if BREAK in t:
            joined = t.replace(BREAK, "")
            words += [joined] if reference is not None and joined in reference else t.split(BREAK)
        else:
            words.append(t)
    return {w for w in words if len(w) >= 4 and not MATH_WORD.fullmatch(w)}


def _negations(tokens: list[str]) -> dict[str, int]:
    words = [w for t in tokens for w in t.split(BREAK)]
    return {w: words.count(w) for w in NEGATIONS if words.count(w)}


# Items whose text after the tombstone is proof content and is kept in the CSV proof
# (see REVIEWED_TAILS in original/extraction/assemble_csv.py).
KEPT_TAILS = {"3.21"}


def raw_proof_text(item: dict) -> str:
    lines: list[str] = []
    for proof in item["proofs"]:
        lines.append(PROOF_HEADER.sub("", proof["header"]))
        lines.extend(proof["lines"])
        if item["number"] in KEPT_TAILS:
            lines.extend(proof["tail"])
    return _join_lines(lines)


def audit() -> list[str]:
    raw = {it["number"]: it for it in json.loads(RAW.read_text(encoding="utf-8"))}
    with PLAIN.open(newline="", encoding="utf-8") as f:
        plain = {r["number"]: r for r in csv.DictReader(f)}
    with LINKED.open(newline="", encoding="utf-8") as f:
        linked = {r["number"]: r for r in csv.DictReader(f)}

    problems: list[str] = []
    if set(plain) != set(linked) or set(plain) != set(raw):
        problems.append("item numbers differ between items_raw.json and the two CSVs")
    for number, row in linked.items():
        for col in SHARED:
            if plain.get(number, {}).get(col) != row[col]:
                problems.append(f"{number}: column {col!r} differs between the plain and Lean-linked CSV")
        item = raw.get(number)
        if item is None:
            continue

        # Statement: raw lines can run on into the following prose, so check one way.
        csv_stmt = _tokens(row["statement"])
        raw_stmt = _tokens(_join_lines(item["statement_lines"]))
        csv_words = _prose(csv_stmt)
        extra = sorted(csv_words - _prose(raw_stmt, csv_words) - _prose(_tokens(item.get("title", ""))))
        if extra:
            problems.append(f"{number}: statement words not in the dissertation text: {extra}")
        for word, count in _negations(csv_stmt).items():
            if raw_stmt.count(word) < count:
                problems.append(f"{number}: statement has {count}x {word!r}, the dissertation text fewer")

        # Proof: both directions.
        csv_proof = _tokens(row["proof"])
        raw_proof = _tokens(raw_proof_text(item))
        csv_words = _prose(csv_proof)
        raw_words = _prose(raw_proof, csv_words)
        missing = sorted(raw_words - csv_words)
        added = sorted(csv_words - raw_words)
        if missing:
            problems.append(f"{number}: proof drops dissertation words {missing}")
        if added:
            problems.append(f"{number}: proof adds words {added}")
        if _negations(csv_proof) != _negations(raw_proof):
            problems.append(f"{number}: proof negations {_negations(csv_proof)} "
                            f"differ from the dissertation's {_negations(raw_proof)}")
    return problems


def main() -> int:
    problems = audit()
    for p in problems:
        print(p, file=sys.stderr)
    if not problems:
        print("107 statements and proofs match the dissertation text (prose words and negations).")
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
