# Extraction pipeline — "Principal Elements of Mixed-Sign Coxeter Systems" (J.K. Armstrong, FSU 2012)

This package contains the exact code used to extract all 107 numbered mathematical
statements (with proofs, pages and sections) from the dissertation PDF into:

    mixed_sign_coxeter_statements.csv   (107 rows, columns: number, type, statement, page, section, proof)

## Contents

```
extraction/
├── slice_items.py      # Step 1: PDF -> items_raw.json  (font-based state machine)
├── prep_chunks.py      # Step 2: split items into transcription chunks
├── write_ch1.py        # Step 3a: Chapter 1 transcription (7 items, hand-transcribed)
├── fix_notation.py     # Step 4: batch notation corrections on the clean JSON
├── audit_notation.py   # Step 5: QA helper (find suspicious notation patterns)
├── assemble_csv.py     # Step 6: merge, clean, sort, write CSV + full QA
├── data/
│   ├── items_raw.json        # output of Step 1 (107 items, raw text)
│   ├── clean_ch1.json        # transcribed items, Chapter 1 (7)
│   ├── clean_ch2a.json       # transcribed items, 2.1-2.35 (35)
│   ├── clean_ch2b.json       # transcribed items, 2.36-2.65 (30)
│   ├── clean_ch3a.json       # transcribed items, 3.1-3.20 (20)
│   └── clean_ch3b.json       # transcribed items, 3.21-3.35 (15)
└── README.md
```

The `data/` folder is included so the final CSV can be regenerated from Step 6
onward without re-running the transcription step.

## Requirements

- Python 3.8+
- PyMuPDF (`pip install pymupdf`)
- The dissertation PDF, only for Step 1 (`slice_items.py`). Put it at
  `original/extraction/FSU_migr_etd-4697.pdf` or point `DISSERTATION_PDF` at it.

All paths live in `paths.py` and default to this folder: the JSON files are read
from and written to `data/` (override with `EXTRACT_WORK`), and the CSV is written
to `../mixed_sign_coxeter_statements.csv` (override with `EXTRACT_CSV`). The scripts
originally hard-coded the paths of the sandbox they were written in.

## Pipeline order

```
PDF ──slice_items.py──> items_raw.json ──prep_chunks.py──> chunks/*.json
    ──(transcription: clean_*.json; ch1 via write_ch1.py)──
    ──fix_notation.py──> audit_notation.py ──assemble_csv.py──> final CSV
```

| Step | Script | Input -> Output |
|------|--------|-----------------|
| 1 | `slice_items.py` | PDF -> `work/items_raw.json` |
| 2 | `prep_chunks.py` | `items_raw.json` -> `work/chunks/ch{1,2a,2b,3a,3b}.json` |
| 3 | transcription (AI-assisted, PDF-grounded) + `write_ch1.py` | chunks -> `work/clean_*.json` |
| 4 | `fix_notation.py` | `clean_*.json` (in place, ~30 fixes) |
| 5 | `audit_notation.py` | read-only pattern audit |
| 6 | `assemble_csv.py` | `clean_*.json` -> final CSV + QA report |

To regenerate the CSV from the included data only:

```bash
cd original/extraction
python assemble_csv.py      # rewrites ../mixed_sign_coxeter_statements.csv byte-for-byte
```

`tests/test_statement_extraction.py` checks in CI that this reproduces the committed CSV.

## How the extraction works (Step 1)

The dissertation is typeset in Computer Modern, which makes the layout
machine-readable through span fonts. `slice_items.py` walks every line of
every page and classifies it by the font of its first span:

| Signal | Meaning |
|--------|---------|
| `CMBX` first span matching `^\w+ \d+\.\d+(\(title\))?\.` | item header (Theorem 2.38., Definition 2.3., ...) |
| `CMBX12` line following a `d.d`-style line | section title text |
| `CMTI` line starting with `Proof` | proof header |
| `■` (font MSAM10, right margin) | QED tombstone — end of proof |
| line at `y0 > 700`, centered, all digits | footer page number |

Other implementation details worth knowing:

- **Page mapping**: printed page = PDF page − 11 for PDF pages 12–78; the
  script verifies this on every page and reports mismatches.
- **Ligature normalization**: `\ufb00`–`\ufb04` (ff, fi, fl, ffi, ffl) are
  expanded. Without this, "Definition" appears as "Deﬁnition" and item
  headers are missed — this was the #1 silent-failure bug.
- **`sort=False`** in `get_text('dict')`: PyMuPDF re-orders spans by default,
  which scrambles multi-segment display formulas.
- **State machine** (`walk`): a `collect` region tracks whether subsequent lines
  belong to a statement or to a proof; the QED tombstone or the next header closes
  it. Each proof records whether a tombstone closed it (`closed`). Text after a
  tombstone on the same line goes to the proof's `tail`. A bare `Proof.` after a
  restated header (Theorem 1.1 in 2.6.1) attaches to that item. Every case where
  text cannot be placed is printed as a `WARNING:` instead of being dropped
  silently: a proof with no tombstone, a proof header with no item, a tombstone
  inside a statement, an item with no printed page, and a page-mapping mismatch.
- **Validation** (`validate`): after the walk it checks each chapter for
  gaps/missing numbers (Ch1: 1–7, Ch2: 1–65, Ch3: 1–35 — none missing), the
  total (107) and that every item has a section in its own chapter, and exits
  non-zero if any check fails. `tests/test_extraction_pipeline.py` exercises the
  state machine on synthetic lines, so this runs in CI without the PDF.

## Transcription step (Step 3)

Raw PDF text keeps the linearized math of a two-column-era LaTeX file
(e.g. matrices spilled across lines, `A_1-` for `\Gamma_{-}`). The raw items
were transcribed into LaTeX-style inline math by reading the PDF pages for
each chunk and cross-checking ambiguous glyphs against their font/size/baseline
data. Chapter 1 (7 items) was fully hand-verified and lives in
`write_ch1.py` as a literal. The five `clean_*.json` files are the final
transcription results and are included so this step does not need repeating.

Notation conventions used in the CSV:

- LaTeX-style inline math without `$` delimiters (`\Gamma_{-}`, `s_1 s_2 \cdots s_n`, `\mathcal{O}`).
- Block matrices inlined as `[A, B; C, D]` (rows separated by `;`).
- Display formulas folded inline; multi-line alignment collapsed to one line.
- Original spelling kept as printed (e.g. "Sylvesters criterion"), typos not corrected.
- Text physically present after a proof's tombstone but not part of the proof is excluded.
  The one exception is Lemma 3.21, whose printed proof has a tombstone after the first
  argument and then gives a second one ("Alternatively, ...", relation (3.21.3)); that
  argument is kept in the proof. `assemble_csv.py` refuses to run if any other tail says
  "Alternatively" or cites the item's own equation numbers, until it is reviewed and listed
  in `REVIEWED_TAILS`.
- `assemble_csv.py` normalizes each cell: ASCII quotes and minus signs, single spaces, no
  space before punctuation or after `(` (so `f : X` in the JSON becomes `f: X`).

## Notation fixes applied (Step 4, `fix_notation.py`)

Verified against glyph coordinates (minus sign at 8 pt below the baseline =
subscript, not superscript):

- `\widetilde{A}^{-n}` -> `\widetilde{A}_{-n}` (and `-2`, `-4`, `-(n)` variants)
- `\Gamma^-` -> `\Gamma_{-}`
- stray `]` after `A_n(+, -)` graph names removed
- standalone group symbol `\mathcal{O}` vs plain `O(V)` disambiguated (rendered-page check)
- the sentence after Definition 2.43 that restates Theorem 1.4 is dropped from the statement;
  the dropped text is kept in the item's `notes`

The script is idempotent: run on the committed `data/` it changes nothing and prints
`leftovers: 0`. `tests/test_extraction_pipeline.py` checks this in CI.

## QA (Step 6, built into `assemble_csv.py`)

The assembler writes the CSV to a temporary file, re-opens it and checks:
duplicates, sections missing from its `SECTIONS` table, empty statements, empty
proofs where the dissertation prints one, malformed page numbers, newline or
non-ASCII characters in cells, leftover artifacts (■, TODO, XXX, undefined, NaN, 【,
U+FFFD), proof tails that look like proof content (see above), the row count (107)
and numbering completeness per chapter. If any check fails it exits non-zero and the
CSV is not replaced. On the committed data it prints `problems: NONE`, then sample
rows (including 2.38) for spot-checking.

## Known printed errata (kept as printed in the CSV)

The CSV transcribes the dissertation as printed, typos included. These are the known
mathematical slips in the printed text. The Lean formalization proves the corrected
statements.

| Item | Where | Printed | Should read |
|------|-------|---------|-------------|
| Corollary 1.3 | proof, p. 43 | "a reflection system (W, S, B) is a classical Coxeter system if and only if it does not satisfy the Deletion Property" | "... if and only if it satisfies the Deletion Property" (Theorem 3.9) |
| Corollary 1.3 | proof, p. 43 | "do not have the Deletion Property by 1.6" | "... by Theorem 1.2" |
| Theorem 1.4 | proof, p. 20 | "P = [-I_{n_1}, 0; 0, I_{n_1+n_2}]" (three times) | "P = [-I_{n_1}, 0; 0, I_{n_2}]": the second part N₂ has n₂ nodes (Remark 2.42), so I_{n_1+n_2} does not fit. With I_{n_2} the identity Pᵀ B(Γ) P = −B(Γ₋) holds. |
| Theorem 1.6 | proof, p. 44 | "the signature is (0, n, 0)" | "(0, n + 1, 0)": Ã₋ₙ has n + 1 nodes (Definition 3.24). The rest of the definiteness argument is right: for even n the cycle has odd length n + 1, so det B_n = 4 and B_n is positive definite. |
| Theorem 1.6 | proof, p. 44 | "We show that −B_n is positive definite" | "We show that B_n is positive definite" (B_n = −B(Ã₋ₙ), as the next sentences use it) |
| Corollary 2.38 | statement, p. 18 | "isomorphic iff ... conjugate reflection systems", with conjugacy as in Definition 2.29 (`B₂ = ± Pᵀ B₁ P`, `P ∈ 𝒪`) | The printed iff holds for `+` conjugacy. With `±`: "Γ₁ ≅ Γ₂, or Γ₁ is bipartite and Γ₂ ≅ (Γ₁)₋" (Corollary 1.5). Smallest witness: a single `+` node and a single `−` node (`B₂ = −B₁`, but `2 ≠ −2`). Lean proves the permutation-matrix case (`graphIso_iff_perm_conjugate`) and the signed-permutation `+` case for connected forms (`corollary_2_38_signedPerm_iff`: `|B|`-diagrams isomorphic and every cycle with the same sign product). |
| Remark 2.30 | statement | "Pᵀ = P = P⁻¹" for P ∈ 𝒪 | "Pᵀ = P⁻¹". `P = Pᵀ` holds only when P is an involution; a 3-cycle in 𝒪 is not symmetric. |
| Example 2.36 | statement | `B₁ = [2, −1; −1, 2]` for `(s₁s₂)⁴ = 1` | The off-diagonal entry should be `−√2` (label 4). With `−1` the order of `s₁s₂` is 3. |
| Example 2.36 | statement | the 4-generator system with form `B₂` is a presentation of D₈ | It is not. `B₂` is a 4-cycle with every label 4, its form is indefinite and its group is infinite (`example_2_36_B2_infinite`). |
| Theorem 3.9 | statement, p. 31 | "classical Coxeter system", defined by the form in Definition 3.4 | Read "the generators give a faithful Coxeter presentation" (the sense of [BB05]). With the form definition, even up to conjugacy, ⇐ fails for general reflection systems: `I₂(5)` built with `B₀₁ = −2 cos(2π/5)` has `s₀s₁` of order 5 and the Deletion Property, but `|B₀₁| = 0.618 ≠ 1.618`. Lean proves the presentation version (`theorem_3_9_classical_iff_deletion`). (`A₃(−,−,−)` is not a counterexample: its form is `−B(A₃)`.) |
| Proposition 3.12 | statement | "a sequence of principal elements {w_p}" | "a sequence of elements {w_p}": their lengths grow, and principal elements of a rank-2 group have length at most 2. |
| Example 3.16 | statement | `s₂(s₁s₂)ᵏ = [f₂ₖ₊₁, f₂ₖ; −f₂ₖ₊₂, −f₂ₖ₊₁]` | `(−1)ᵏ` times that matrix (`example_3_16_s2_mul_pow`). |
| Example 3.16 | statement | `We₂` contains `[f₂ₖ; −f₂ₖ₋₁]` | `[f₂ₖ; −f₂ₖ₊₁]`, and both lists need `±`. `example_3_16_roots` lists all roots. |
| Lemma 3.17 | statement | "If m(i, j) = ∞ or δ_i δ_j = −1 then the element s_i s_j has infinite order" | For `δ_i δ_j = −1` also ask for `m(i, j) ≠ 2`. With `m(i, j) = 2` the two reflections commute and `s_i s_j` has order 2 (`lemma_3_17_label_two`). |
| Definition 3.24 | statement | "a graph is not bipartite exactly when the graph contains an even cycle" | "an odd cycle" (Proposition 2.41) |
| Remark 3.26 | statement | "if n is even then W(Ã_n) has finite order" | "W(Ã₋ₙ) has finite order" |
| Theorem 3.28 | statement, p. 46 | `w₂` is any Coxeter element of `W(Γ/(r_i))` | `w₂` multiplies the remaining nodes in the same order as `w₁`. If `Γ/(r_i)` contains a cycle, its Coxeter elements have different spectral radii, and even `≥` can fail: `theorem_3_28_order_counterexample` has 5 nodes, with `λ(w₁) ≈ 14.4` and `λ(w₂) ≈ 27.8`. If `Γ/(r_i)` has no cycles, any order is allowed (`theorem_3_28_deleteNode_of_isAcyclic`). |
| Theorem 3.28 | statement, p. 46 | "λ(w₁) > λ(w₂)" | "λ(w₁) ≥ λ(w₂)", strict only under extra hypotheses. For any spherical or affine graph both sides are 1, e.g. classical `A₃` and `A₂`. With the order of the row above, Lean proves `≥` for every classical graph, and for a connected graph with at least two nodes it proves that `>` holds exactly when the graph is indefinite (`theorem_3_28_spectralRadius`, `theorem_3_28_spectralRadius_lt_iff`). |

The statements of Corollary 1.3 and Theorems 1.4 and 1.6 are printed correctly; their slips are in the proofs. The items whose statement is wrong have the `lean_status` `Verified (corrected statement)` in the CSV, except Remark 3.26, where the slip does not affect what is proved. `data/fidelity.yml` compares every item with its Lean text.

## Re-checking the transcription

`python scripts/maintenance/audit_statement_extraction.py` (run in CI through
`tests/test_statement_extraction.py`) compares every CSV row with
`data/items_raw.json`, the raw PDF text. It checks that the prose words and every
negation ("not", "only", "cannot", ...) survive transcription, and that the plain
and Lean-linked CSVs agree.
