# Contributing

Thank you for your interest. This repository checks the results of a 2012 dissertation
on mixed-sign Coxeter systems in Lean 4 and in Python, and it carries a few open
questions that are still genuinely open. You do not need to know Lean, Python and
group theory all at once: most tasks need only one of them.

If Coxeter groups are new to you, start with
[The Idea in Ten Minutes](https://jkylearmstrong.github.io/mixed.sign.coxeter.systems/introduction.html)
and [Rank 2 by Hand](https://jkylearmstrong.github.io/mixed.sign.coxeter.systems/rank-two.html).

## Where to start

Pick by background. Before starting something large, comment on the matching issue (or
open one) so that work is not duplicated.

### Linear algebra and Python: extend the Question 3.35 search

Question 3.35 asks whether some "type" of principal element always minimizes the
spectral radius. [`principal_search.py`](src/mixed_sign_coxeter/principal_search.py)
answers it exhaustively for every connected simply-laced graph with a cycle on up to 6
nodes (results in [`notes/open-questions-notes.md`](notes/open-questions-notes.md)).
Pushing it to 7 nodes is an approachable first project that could find new
counterexamples or patterns. The bottleneck is brute force, not arithmetic:

- `cyclic_graphs(n)` loops over all `2^(n(n-1)/2)` edge sets and canonicalizes each by
  trying all `n!` relabellings. That is about 2 million edge sets times 5,040
  permutations at `n = 7`. There are only 853 connected graphs on 7 nodes (842 of them
  with a cycle), so a graph generator such as `networkx.graph_atlas_g()` or nauty's
  `geng` removes this cost.
- `orientation_radii` tries all `n!` orders for every signing, although many orders give
  the same acyclic orientation. Enumerating acyclic orientations directly, or one per
  class up to source/sink flips (whose principal elements are conjugate, so they have
  the same spectral radius), cuts this down.
- The characteristic polynomials are exact integer computations and are already fast.

`n = 6` takes about 3 minutes today (`python -c "from mixed_sign_coxeter.principal_search
import search_question_3_35 as s; print(s(6).counts())"`). The existing `n <= 5` checks in
`tests/test_verifications.py` must still pass; add the `n = 7` table to the notes.

### Lean: small, hand-written lemmas

The upstreaming plan is one small Mathlib PR at a time
([`notes/review-v0.0.1.md` §5](notes/review-v0.0.1.md#5-integration-tips)). Good first
Lean tasks:

- **Bipartite iff no odd cycle.** This closes a TODO in Mathlib's
  `Combinatorics/SimpleGraph/Bipartite.lean` and is the planned first upstream PR. The patch
  against Mathlib master, and what to do before posting it, are in
  [`lean/mathlib_pr/`](lean/mathlib_pr/README.md).
- **Readable challenge statements.** A few statements in `lean/Challenge.lean` print
  in the fully explicit `@`-form. Adding a short `notation` or `abbrev` for the objects they
  mention, so that they read like the dissertation, is self-contained
  ([review §7.3](notes/review-v0.0.1.md#73-next-steps-in-order-of-value)).
- **Kernel-check the drafts.** Add `MathlibDraft` to a `lake check` run.

### Mathematics: the open questions

Question 2.59 (conjugacy classes of principal elements on graphs with cycles) and
Question 3.35 are both open. The notes above collect what the computations show so far.

### Writing

Explanations, examples and corrections to the portal (`website/*.qmd`) are always
welcome. If something on the site or in the README confused you, an issue saying so
helps too.

## Setting up

**Python** (3.10 or later; the package is not on PyPI):

```bash
pip install -e ".[dev]"
pytest
```

**Lean** (the toolchain is pinned in `lean/lean-toolchain`; install it with
[elan](https://github.com/leanprover/elan)):

```bash
cd lean
lake exe cache get
lake build --wfail
```

**Website** (needs [Quarto](https://quarto.org) and `pip install jupyter matplotlib
shinylive`): `quarto render website`. The rendered site goes to `_site/`, which git
ignores. CI rebuilds it on every pull request and deploys it from `main`, so rendered files
are never committed. `docs/` holds the writeup's source, and hand-written notes go in `notes/`.

**Writeup** (also needs `pip install pandas tabulate`, and LaTeX for the PDF, e.g.
`quarto install tinytex`): `quarto render docs/mixed_sign_coxeter.qmd` writes the HTML, PDF
and DOCX next to the source. Git ignores them too, and CI copies them into the site.

## Conventions

- **Computations are in Python.** Please do not add GAP or Maple scripts; port them to
  the package instead (as was done for Appendix D).
- **Lean stays `sorry`-free and warning-free.** CI builds with `lake build --wfail`.
  New files use the module system (`module`, `public import`) and the standard header:

  ```lean
  /-
  Copyright (c) 2026 <your name>. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  -/
  ```

- **Keep the traceability links current.** If you move or add a Lean declaration that
  the docs or `data/theorems.yml` link to, run `python scripts/maintenance/sync_theorem_registry.py`
  (`tests/test_traceability.py` fails otherwise). If you add a theorem that the
  dissertation states, consider adding it to the comparator challenge with
  `python scripts/maintenance/make_challenge.py`.
- **Counts and versions are computed, never typed.** In a `.qmd` page write, for example,
  `` `{python} facts.modules()` ``; the values come from `scripts/maintenance/project_facts.py`
  (`tests/test_project_facts.py` fails on a typed count). When a value quoted in the README
  changes, run `quarto render README.qmd`. After a release has been checked, run
  `python scripts/maintenance/record_verification_run.py <run id>`.
- **Functions live in the package, not in the pages.** A `.qmd` page should import what it
  uses from `mixed_sign_coxeter`, so that readers can reuse it (`tests/test_pages.py`
  checks this). Page formatting helpers go in `website/_site_helpers.py`.
- **Python lint and types.** `pip install -e ".[lint]"`, then `ruff check .` and `mypy`
  (strict, `src/` only). CI runs both. The settings are in `pyproject.toml`.
- **Newer Lean versions.** The Lean pin only moves on purpose. A weekly job
  (`.github/workflows/lean-latest.yml`) builds the library on the newest Mathlib release and
  opens an issue if that fails. To try it yourself, run
  `python scripts/maintenance/latest_mathlib.py --write`, then `lake update` in `lean/`.
- **Tests.** Python changes come with a test in `tests/`. CI runs `pytest` on Python
  3.10, 3.12 and 3.13, `lake build --wfail`, and a full site render.
- **AI-assisted contributions** are fine here; say so in the pull request. Mathlib has
  its own policy on AI use, which upstream PRs must follow.

## Pull requests

Branch from `main`, keep each pull request to one topic, and describe what it changes
and how you checked it. Link the issue it closes (`Closes #N`).

## Releasing (maintainer)

1. In a pull request, set the same version in `pyproject.toml` and `CITATION.cff` and date
   the changelog heading.
2. After the merge, tag that commit `vX.Y.Z` and publish a GitHub release (or pre-release)
   for the tag.
3. The release starts [`release.yml`](.github/workflows/release.yml), which checks that the
   three versions agree and uploads the package to PyPI, and Zenodo archives the source zip
   under a new DOI. Neither can be replaced afterwards: a mistake needs a new version.

Zenodo reads its metadata from `CITATION.cff`. Files listed in `.gitattributes` are left out
of the source zip because they carry the dissertation's text (see [NOTICE](NOTICE)).

## License

By contributing, you agree that your contributions are licensed under the
[Apache License 2.0](LICENSE), the license of this repository.
