# Changelog

Notable changes to this repository. The full release notes are on the
[releases page](https://github.com/jkylearmstrong/mixed.sign.coxeter.systems/releases).
Versions follow the git tags; `pyproject.toml` and `CITATION.cff` carry the same number.

## Unreleased

- Added a plain-language introduction ("The Idea in Ten Minutes") and a rank-2 page
  ("Rank 2 by Hand") to the portal, and a "Start Here" path to the README.
- The README examples no longer need `sys.path` changes: install the package with
  `pip install -e ".[dev]"`. The README now uses rank 2 as its first worked example.
- README: current verification status (v0.0.3), the Mathlib-first upstreaming plan, and
  clearer wording for the 107 extracted statements and the 18-entry registry.
- Added `LICENSE` (Apache 2.0, as the Lean headers already stated), `CONTRIBUTING.md`
  and this changelog.
- Removed the planning note `src/mixed_sign_coxeter/to_do.txt` from the package.

## v0.0.3 (2026-11-29)

- Lean build warnings from 78 to 0; CI builds with `lake build --wfail`.
- All 26 modules moved to Lean's module system.
- `lake comparator --paranoid` accepts the 113-theorem challenge with all six bundled
  kernels, and gates the release workflow. The whole-closure `--paranoid` check runs
  under a 12 GB memory cap (nanoda has no verdict for the full closure).

## v0.0.2 (2026-11-29)

- Independent kernel verification of v0.0.1, and the comparator challenge
  (`lean/Challenge.lean`) stating 113 dissertation theorems.
- `MathlibDraft/ReflectionSystem.lean` revised after the mathlib4 review; the 11
  upstream PRs were closed unmerged on 2026-11-27.
- Whole-repository dependency graph; extraction audit for all 107 statements; build
  warnings from 384 to 78.

## v0.0.1 (2026-11-28)

- Initial pre-release: 26 `sorry`-free Lean modules covering Chapters 1–3, the
  `mixed_sign_coxeter` Python package, the Quarto portal and the Manim slides.
