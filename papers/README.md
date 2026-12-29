# One library for each paper

Each folder holds one published paper: its list of statements, a Lean library, Python checks and a
table that links the three. All are made with the code in `pipeline/`; only the data differ.

| Step | Who does it | What it does |
|---|---|---|
| 1. `extract.py` | script | cuts every numbered statement out of the PDF, with its page, section and citations |
| 2. transcription | AI, from the PDF pages | writes each statement as readable text with LaTeX |
| 3. `audit.py` | script | checks that no word or negation changed (formulas are not checked) |
| 4. `links.yml`, `lean/`, `checks/` | AI | decides what each statement means, and writes the Lean and the Python |
| 5. Lean, `pytest`, `build.py` | script | checks the proofs, compares Lean with Python, builds the table and the graph |
| 6. `join.py` | script, from `joined/joins.yml` (AI) | puts the three networks together at the joins that Lean proves |
| 7. `index.py` | script, from `sources.yml` (AI) | builds the index by author |

The `decisions` in `links.yml` are the points that the paper's author should check.

The text of the papers stays out of git (`private/`): both are under arXiv's non-exclusive licence,
which does not allow others to republish them. `items.json` has only numbers, types, pages and citations.

## Run it yourself

First install the Python package, and Lean if you want the proofs, as
[Run it yourself](../README.md#run-it-yourself) in the main README says. Then, from the top folder:

| What | You need | Command |
|---|---|---|
| Run the Python checks | Python | `pytest papers` |
| Look up who wrote something | Python | `python papers/pipeline/index.py --find lemma_2_7` |
| Rebuild the tables, the graphs and the index (5 to 7) | Python | `python papers/pipeline/build.py papers/valdivia-1006.4409`, then `papers/pipeline/join.py` and `papers/pipeline/index.py` |
| Check a paper's proofs (5) | Lean | `cd papers/valdivia-1006.4409/lean`, then `lake build` |
| Compare Lean's numbers with Python's (5) | Lean and Python | `python papers/valdivia-1006.4409/checks/compare_with_lean.py` |
| Read the graph from Lean again (5) | Lean and Python | `build.py` as above, with `--refresh-lean` |
| Cut the statements out of the PDF (1) | the PDF from arXiv, and `pip install -e ".[papers]"` | `python papers/pipeline/extract.py papers/valdivia-1006.4409 paper.pdf` |

The folder for the other paper is `papers/hironaka-1110.1013`, and `papers/joined/lean` builds all
three libraries together. Use version 3 of either PDF ([1006.4409v3](https://arxiv.org/abs/1006.4409v3),
[1110.1013v3](https://arxiv.org/abs/1110.1013v3)).

**What you cannot repeat from this repository.** Step 3 compares the transcription (step 2) with the
PDF, and the transcription is the papers' text, so it is not here. You can write your own in
`private/statements.yml` and audit that. Steps 2 and 4 and the two `.yml` files are readings by AI:
running them again would not give the same words.

`joined/` imports the three libraries and changes none of them. `JOINS.md` lists where they meet, what
fails when it is carried across, and which statements need more than one paper. `dissertation/graph.json`
is the dissertation's network in the same format. Both come from `pipeline/join.py`.

Each `lean/` folder is a Lake package of its own. It imports the dissertation's library, so results
that exist there are used and not copied. To move a paper to its own repository, change the
`require` in its `lakefile.toml` as the comment there says.

## How each file was made

| File | Made by |
|---|---|
| `*/items.json` | `extract.py` finds the statements in the PDF, and `build.py` writes the file without their text |
| `*/lean_graph.json` | `build.py --refresh-lean` and `join.py --refresh-lean`, from the compiled Lean |
| `*/STATEMENTS.md`, `*/graph.json` | `build.py` |
| `dissertation/graph.json`, `joined/graph.json`, `joined/JOINS.md` | `join.py` |
| `authors.json`, `AUTHORS.md` | `index.py` |
| `*/paper.yml`, `*/links.yml`, `joined/joins.yml`, `sources.yml` | written by AI (Claude), not by a script |
| `*/lean/**/*.lean`, `*/checks/*.py`, `pipeline/*.py` | written by AI (Claude); Lean checks the proofs and `pytest` runs the checks |
| `website/hironaka-lemma-2-7.qmd`, `website/valdivia-lemma-2-2.qmd` | written by AI (Claude); a test compares their Lean with the source files |

Tests rebuild the tables, the graphs and the index and fail if a committed copy is out of date. They start
from the committed `items.json` and `lean_graph.json`, which need the PDF and a Lean build to make again.

## Who wrote what

[`AUTHORS.md`](AUTHORS.md) lists every numbered statement by author, with its page and the Lean and
Python that belong to it. `authors.json` has one entry for each statement, Lean declaration and Python
function, with its author, work, statement and page. To look one up:

    python papers/pipeline/index.py --find lemma_2_7

A helper that no statement names gets the source of its module in `sources.yml`, and is marked as a
helper. Results that are in none of the papers say `this project`. A new module without a source fails
the tests. After adding a declaration, run `join.py` and `index.py` again.

## What is kept out

Points where a reading is not settled are marked `open` or left out. They are collected in `private/` until the
project's owner has reviewed them.
