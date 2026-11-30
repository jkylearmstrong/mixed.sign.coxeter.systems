# Changelog

Notable changes to this repository. The full release notes are on the
[releases page](https://github.com/jkylearmstrong/mixed.sign.coxeter.systems/releases).
Versions follow the git tags; `pyproject.toml` and `CITATION.cff` carry the same number.

## v0.0.4 (2026-11-30)

- New Lean module `PrincipalSpectra`: Theorem 3.34, Question 3.35 and Remark 3.30 are
  proved as statements about the eigenvalues and spectral radius of the graphs' principal
  elements, not only about roots of annihilating polynomials.
- New Lean module `CosineGraph`: mixed-sign graphs with real edge cosines in [−1, 1], and
  the rank-3 signature theorem with its exact degenerate locus (`rank3_det_eq_zero_iff`).
  Python mirror in `mixed_sign_coxeter.cosine_graph`.
- The comparator challenge grows from 113 to 120 theorems (none removed); 28 Lean modules.
- Corollary 1.3 is also proved for the `±` conjugacy of Definition 2.29
  (`corollary_1_3_not_pm_conjugate_to_classical`), and Lemma 3.25's conclusion is stated:
  `W(Ã₂)` and `W(Ã₋₂)` are not isomorphic (`lemma_3_25_not_isomorphic`).
- Corollary 2.38 for signed permutations (`corollary_2_38_signedPerm_iff`): `B₂ = Pᵀ B₁ P`
  with `P ∈ 𝒪` iff the `|B|`-diagrams are isomorphic and every cycle has the same sign product.
- Python: `spectrum_on_unit_circle()` (exact by Kronecker's theorem for integer principal
  polynomials); `MixedSignCoxeterGraph.classify()` says "positive definite" /
  "positive semidefinite" instead of "spherical" / "affine" when a weight is not a whole
  number; the real-label convention is documented. New portal page "Real Edge Labels".
- `NOTICE`: the dissertation text quoted in `original/` is not covered by the Apache License.
- Example 2.36 (the two presentations of `D₈`) is now marked "Not formalized" in the
  Lean-linked CSV; the Lean identity it pointed to is a generic rank-2 fact.
- Known printed errata for Corollary 2.38, Theorem 3.9 and Theorem 3.28 documented in
  `original/code/README.md`; the Lean-linked CSV marks them "Verified (corrected
  statement)".
- Fixed the in-browser explorer's principal element (the Howlett `U` has diagonal ±1/2).
- Lean docstrings and `data/theorems.yml` now say exactly what each theorem proves.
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
  (`lean/Challenge.lean`) stating 113 challenge theorems.
- `MathlibDraft/ReflectionSystem.lean` revised after the mathlib4 review; the 11
  upstream PRs were closed unmerged on 2026-11-27.
- Whole-repository dependency graph; extraction audit for all 107 statements; build
  warnings from 384 to 78.

## v0.0.1 (2026-11-28)

- Initial pre-release: 26 `sorry`-free Lean modules covering Chapters 1–3, the
  `mixed_sign_coxeter` Python package, the Quarto portal and the Manim slides.
