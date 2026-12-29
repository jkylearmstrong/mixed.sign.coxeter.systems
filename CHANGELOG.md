# Changelog

Notable changes to this repository. The full release notes are on the
[releases page](https://github.com/jkylearmstrong/mixed.sign.coxeter.systems/releases).
Versions follow the git tags; `pyproject.toml` and `CITATION.cff` carry the same number.

## Unreleased

- "Run It Yourself" in the README: three levels (read, run the Python, build the Lean) with download sizes and
  times, for Windows, macOS and Linux. `papers/README.md` now says which pipeline steps can be repeated from
  this repository and which cannot.
- `fresh-install.yml` follows those steps on clean Windows, macOS and Linux machines, and builds the Lean
  libraries under `papers/`. `.devcontainer/` sets up Python and Lean in GitHub Codespaces or VS Code.
- Fixed on Windows: the extraction scripts read their files in the system's encoding, and the index by author
  depended on `/` in paths and on the order of file names.
- `papers/`: a library for each of two published papers, A. D. Valdivia (arXiv:1006.4409) and E. Hironaka
  (arXiv:1110.1013), made with one pipeline: a list of the numbered statements, Lean, Python checks and a
  dependency graph. `papers/joined` proves in Lean where the two papers and the dissertation meet. The
  papers' text is not in the repository.
- Two pages in the style of the √2 example: Hironaka's Lemma 2.7, with a Lean proof that follows the
  paper's own steps, and Valdivia's Lemma 2.2. Each lists how the paper was read.
- `papers/AUTHORS.md` and `papers/authors.json`: an index by author. Every numbered statement, Lean
  declaration and Python function points to who wrote the mathematics, with the statement and page.
  `python papers/pipeline/index.py --find NAME` looks one up, and a test fails when a source is missing.
- New page "One Formula, Three Ways" (`website/product-formula.qmd`), on the web site and in the PDF book:
  the product of the maps `1 - e_k A_k` for any square matrix `A`, in prose, Python and Lean, with its uses
  and its history. The formula is known (Ladkani, arXiv:math/0611201; Boalch, arXiv:math/0308221).
- `lean/MathlibDraft/ProductFormula.lean` proves it over any commutative ring and derives
  the product of twists from it. It also covers words with repeated letters, and Penner's nonnegative
  matrices from unsigned crossing numbers. Theorem 1.1 is derived in `HowlettOfProduct.lean`, so the formula's
  own file depends only on Mathlib.
- Notebook 4: corrected the form of a cycle with all signs `-`. It is negative definite when the number of nodes
  is odd. The theorem is unchanged.
- New page "Deleting a Node, Side by Side" (`website/theorem-3-28.qmd`), on the web site and in the PDF
  book: Theorem 3.28 in math, Python and Lean, with its link to dilatations of surface maps. The PDF
  book now shows Lean symbols and numbered notes, and wraps long code lines.
- The site's menus are For Reviewers, The Book, Verification, Explorer and API Reference. The Book
  menu follows the parts and chapters of the PDF book, and a test keeps the two in step. The
  Dissertation page is merged into What Exactly Was Proved, which now also filters by chapter and
  type; old links to `dissertation.html` still work. The home page says what was proved and what was
  not, and the pages with later results say that they go beyond the dissertation.
- The home page and the book's preface name the book's first audience, readers who know surfaces and
  pseudo-Anosov maps, and start them from the torus example.
- For Reviewers asks whether the same-order condition is the right correction to Theorem 3.28.
- Notebook 6 (`notebooks/06-mirrors-and-spirals.qmd`), for review: the path of a point between two,
  three and four mirrors, with Fibonacci numbers on a hyperbola in rank 2 and on a logarithmic spiral
  in rank 4, and the category of non-symmetric forms behind both sides. New module `mirrors.py`. Its section on
  a dual flips the signs of one colour class of a bipartite graph (`flip_colour`).
- Notebook 5 (`notebooks/05-one-manifold.qmd`), for review: signed cycles with the same number of sign
  changes are Dehn fillings of one 3-manifold, with a volume bound, and balanced node orders have the
  smallest stretch factor. `scripts/analysis/one_manifold_census.py` checks both numerically.
- New page **For Reviewers** (`website/for-reviewers.qmd`): what to read, how long it is, what is
  not proved, how to report a problem, and how AI was used. The README and the home page say so too.
- `lean/Headline.lean`: ten headline theorems with every definition written out, on top of Mathlib
  alone. `lean/HeadlineSolution.lean` proves them from the library, and
  `lake comparator --config comparator-headline.json` checks the pair. The release workflow runs it
  with every bundled kernel.
- The PDF book's preface no longer says that every result is verified by Lean.
- Theorem 3.28 (interlacing) is now proved in Lean for the spectral radius on every classical graph,
  bipartite or not (new module `CoxeterInterlacing`). The spectral radius of a Coxeter element of an
  indefinite classical graph is a real eigenvalue greater than 1 (`spectralRadius_isEigenvalue`).
  Deleting a node never increases it when the other nodes keep their order, and strictly decreases
  it when the graph is connected and indefinite (`theorem_3_28_deleteNode`). If the smaller graph has
  no cycles, any two orders are allowed (`theorem_3_28_deleteNode_of_isAcyclic`). All of this is for
  classical graphs (all nodes positive). It fails with mixed signs: `A₃(+,+,−)` has spectral radius
  1, but its subgraph `A₂(+,−)` has `(3 + √5)/2` (Example 3.29).
- New web page `website/lean-side-by-side.qmd`: four proofs in prose, Python and annotated Lean, from
  line-by-line (√2, new in `lean/Bridges/SqrtTwo.lean`) to a different structure (Theorem 2.58). The
  Penner walkthrough now presents the printed proof of Theorem 2.58 without a verdict.
- Notebook 4 (`notebooks/04-signed-cycles.qmd`), for review: a proof that the twist product of a
  signed cycle is pseudo-Anosov exactly when both signs appear, through annular braids, and one
  family of matrices that contains both the reflections and the Dehn twists. New module
  `signed_cycles.py`; `scripts/analysis/signed_cycle_census.py` checks the proof with SnapPy.
- Notebook 3 (`notebooks/03-signed-trees.qmd`), for review: a proof that the twist product of a
  signed tree is pseudo-Anosov exactly when its bilinear form is indefinite. New module
  `signed_trees.py` (`exceptional_family`, `chain_fraction`, `trees`) runs the case analysis exactly,
  and `scripts/analysis/signed_tree_census.py` checks it against SnapPy.
- New folder `notebooks/`, for review: from ordered signed graphs to products of signed Dehn twists
  on surfaces, a proof for paths and a census of which products are pseudo-Anosov. New module
  `mapping_class.py` (`TwistSurface`, `twist_product`), optional extra `surfaces` (SnapPy), and
  `scripts/analysis/pseudo_anosov_census.py`, which writes `data/pseudo_anosov_census.json`.
- Penner bridge (`lean/Bridges/Penner.lean`): Lemma 2.2 of Valdivia's paper and the matrix step of
  Theorem 3.1 now hold for the spectral radius of every nonnegative matrix, with no eigenvector
  hypothesis. The spectral radius of `[[2, 1], [1, 1]]`, and of `s₀ s₁` in `A₂(+,−)[3]`, is
  proved to be exactly `φ²`.
- The Lean library now builds on Lean 4.37.1 and Mathlib v4.37.1 (it was pinned to v4.35.0).
  Only proofs changed, and three definitions are now marked `noncomputable`; no statement
  changed its meaning. In `lean/Challenge.lean` two of the 221 statements print differently,
  because Mathlib defines polynomial arithmetic through different instances now.
- Folders are now named and split by role, and the README's layout table has a Role column.
  `original/code/` is `original/extraction/`; the hand-written notes moved from `docs/` to
  `notes/`; `scripts/` is split into `scripts/analysis/` (figures and
  analysis, including the published graphs) and `scripts/maintenance/` (keeps files in sync and
  checks them).
- The rendered website and writeup are no longer in git. `quarto render website` now writes to
  the ignored `_site/`, and CI also renders the writeup's HTML, PDF and DOCX, so the published
  copies always match the source. `docs/` keeps sources and notes only.
- New page **What Exactly Was Proved** (`website/fidelity.qmd`, from `data/fidelity.yml`): each of
  the 107 numbered statements against its Lean text, marked same, stronger, weaker, corrected,
  question or prose, with the encoding choices behind the definitions. `tests/test_fidelity.py`
  keeps it in step with the statement index.
- Lean (new modules `Fidelity`, `FidelityResults` and `CoxeterElementSpectrum`, 35 modules, no
  `sorry`):
  - The Lean definitions are proved to agree with the printed ones (Definitions 2.4, 2.8, 2.10,
    2.16, 2.23–2.25, 2.29, 2.44, 2.53, 3.1, 3.4 and 3.24).
  - Theorem 3.27 for every classical Coxeter graph and every Coxeter element, not only bipartite
    ones (`theorem_3_27_general`), and a version of Theorem 3.28 for all classical graphs
    (`theorem_3_28_general`).
  - Results that were covered through a key step are now stated in full: Corollary 2.46,
    Propositions 3.12, 3.19 and 3.32, Lemmas 3.14, 3.17 and 3.25, Remarks 2.26, 3.15, 3.23 and
    3.30, Examples 3.13, 3.16 and 3.29, Theorem 3.34, and the remark in Definition 2.65 that
    principal polynomials are reciprocal.
- New errata in `original/extraction/README.md`: Remark 2.30, Example 2.36, Proposition 3.12, Example
  3.16, Lemma 3.17, Definition 3.24, Remark 3.26, and a second one for Theorem 3.28 (the two
  Coxeter elements must use the same order).
- The comparator challenge now has 226 theorems (none removed).
- The counts and versions in the README, the website, the writeup and the slides are computed by
  `scripts/maintenance/project_facts.py` instead of typed. Kernel verdicts for each release are in
  `data/verification_runs.yml` (read from the workflow logs) and search counts are in
  `data/search_results.json`. `tests/test_project_facts.py` fails on a typed or stale number.
- Packaging: publishing a GitHub release now uploads the package to PyPI as
  `mixed-sign-coxeter` (trusted publishing, `.github/workflows/release.yml`). The PyPI page
  has its own text, `README.pypi.md`.
- `CITATION.cff` has the abstract, keywords and ORCID that Zenodo reads. GitHub's source
  archives, which Zenodo stores, leave out the dissertation's quoted text
  (`.gitattributes`); git clones still have it.
- CI now checks the Python code with `ruff` (all of it) and `mypy --strict` (the package). The
  package is fully annotated; no function changed its behaviour.
- A weekly workflow builds the Lean library on the newest stable Mathlib release and opens an
  issue if that fails (`scripts/maintenance/latest_mathlib.py` moves the pin).

## v0.0.7 (2026-12-28)

- Lean (new modules `Inertia` and `GraphGrowth`, 32 modules, no `sorry`): **growing a graph by
  a node or an edge**. The framework of the page "Adding One Node" is now proved, for cosine
  graphs with any signs:
  - Edge addition: `det B' = det B - 4c adj(B)_ij - 4c² det B∖{i,j}` for every form, singular or
    not (`setEdge_det`), the `2 × 2` form `det B · det K` (`setEdge_det_eq_mul_det`), and the
    signature rule with the matrix `L` (`setEdge_signature`).
  - Node addition: the determinant without inverses (`addNode_det`), Haynsworth inertia
    additivity (`haynsworth`) and the signature rule (`addNode_signature`), the characteristic
    polynomial (`addNode_charpoly`) and the secular equation (`addNode_eigenvalue_iff_secular`).
  - For singular forms: each eigenvalue count goes up by 0 or 1 for a node and moves by at most
    1 for an edge, also at every threshold (Cauchy interlacing).
  - Construction: the graphs built from one node by adding nodes and edges with cosines in `C`
    are exactly the loop-free graphs with cosines in `C` (`builtFrom_iff`); for `C = {1/2}`,
    the simply-laced graphs (`simplyLaced_iff_builtFrom`).
  - Special cases: the path recursion and signature step, and the determinant of every cycle
    (`path_det_succ_succ`, `path_signature_succ_succ`, `cycle_det`).
- New registry entry `graph_growth`; the comparator challenge now has 183 theorems (none removed).
- The functions that were defined inside the Quarto pages are now part of the package, and
  the pages import them:
  - `rank_two`: `alternating_word`, `generalized_fibonacci`, `pell` and
    `mixed_rank_two_power` (the closed form of `(s₀ s₁)^k` for `(+,−)` and any label).
  - `root_sign` (positive, negative or neither), `format_signs`, `random_cosine`,
    `random_cosine_graph` and the property `CosineCoxeterGraph.cosines`.
  - `plotting` (new optional extra `[plot]`): `draw_signed_graph`, `draw_roots`,
    `root_legend`.
  - `numeric`: NumPy versions of the forms, signature and principal element, for sampling.
    The browser Explorer now runs this same file instead of its own copy of the formulas.
- The code behind the tables and figures on "Rank 3 with Real Cosines", "Rank 4 by
  Induction", "Cycles by Insertion" and "Adding One Node" can be unfolded on the page. The
  Examples page shows the drawing and sampling functions, and the API reference covers
  `sign_blocks` and the new modules.
- Fixed: `node_addition`, `edge_addition` and `path_pivots` could return a wrong determinant,
  Schur complement or pivot for some rational cosines (an approximation by roots in place of
  the exact fraction, for example for 3473/125).
- Fixed: the browser Explorer did not start with current Shinylive releases.

## v0.0.6 (2026-12-24)

- Lean (new module `SignBlocks`, 29 modules, no `sorry`): **sign-block rigidity**. For any
  cosine graph whose nodes have same-sign cosine sums `∑ |c| ≤ 1` (for example, every node
  has at most one neighbour of its own sign), `p ≤ #plus`, `q ≤ #minus`, and the signature
  is `(#plus, #minus, 0)` whenever `det B ≠ 0` (`signature_of_sameSignDominant`). Behind it
  is a general dimension count for any reflection system: a semidefinite coordinate block of
  size `|T|` bounds the opposite eigenvalue count by `n - |T|`.
- Lean: paths of any length with no three consecutive equal signs are rigid
  (`path_signature_of_runs_le_two`); an all-plus path on `n` nodes has at most `⌊n/3⌋`
  negative eigenvalues (`path_allPlus_negEigenCount_le`).
- Lean: all six rank-4 path sign patterns, with the determinant for any signs
  (`path4_det`); the 4-cycle determinant (`cycle4_det`), the rigid squares `(+,+,−,−)` and
  `(+,−,+,−)`, and the all-plus square taking `(4,0,0)`, `(3,1,0)` and `(2,2,0)`; the
  pentagon `(−,−,+,+,+)` taking `(3,2,0)` and `(2,3,0)` while `(−,+,−,+,+)` is rigid;
  the node-addition determinant (Schur complement).
- Python: new module `sign_blocks` (`path_graph`, `cycle_graph`, `sign_runs`,
  `is_same_sign_dominant`, `sign_block_signature`, `path_is_rigid`, `cycle_is_rigid`,
  `path_negative_range`, `path_pivots`, `node_addition`, `edge_addition`).
- New portal pages "Rank 4 by Induction", "Cycles by Insertion" and "Adding One Node".
- "Rank 3 with Real Cosines": a 3D figure of the det B = 0 set for the triangle (drawn from
  the exact formulas at build time) and the rank-4 classical paths A₄, B₄, F₄, H₄ and C̃₃
  with exact determinants and signatures.
- "Rank 2 by Hand": new section "What if m is not a whole number?" (rational m = p/q gives the
  dihedral group of order 2p, irrational m a dense infinite group; signature and spectral
  radius cannot tell them apart), with a table and a unit-circle figure computed at build time.
- "Rank 2 by Hand": new section comparing the classical affine pair (+,+) at m = ∞ with the
  mixed pair (+,−): isomorphic abstractly but not conjugate as reflection groups, with linear against
  exponential (Pell number) growth, the quotient map from mixed to classical, a table and a root figure computed at build time.
  Also fixed on that page: the m = 3 mixed root list and figure were drawing a classical m = 4 system.
- Lean: `OddCycleSingleDefect.lean` no longer relies on `ring` falling back to `ring_nf`.
- Lean (`RankTwo`): for the mixed pair (+,−) at m = ∞, `(s₀ s₁)^k` is `(-1)^k` times a matrix
  of Pell numbers for every k ≥ 1 (`rank2Graph_pm_inf_pell_powers`).
- Lean (new module `RankTwoGroups`, 30 modules): every rank-2 reflection group is dihedral
  (`rank2MulEquivDihedral`). For 3 ≤ m < ∞ the classical group W(+,+)[m] is the quotient of the
  mixed group W(+,−)[m] by the powers of `(s₀ s₁)^m` (`rank2_mixed_to_classical_quotient`); at
  m = ∞ the two are isomorphic as abstract groups (`rank2_inf_mixed_equiv_classical`) but not
  conjugate as matrix groups (`rank2_inf_mixed_not_conjugate_classical`).
- New registry entries `sign_block_rigidity`, `rank2_infinity_pell_powers` and
  `rank2_mixed_classical_quotient` (22 entries). The comparator challenge grows from 132 to
  162 theorems (none removed).

## v0.0.5 (2026-11-30)

- Lean (`CosineGraph`): the all-plus rank-3 path with real edge cosines is positive
  definite exactly when `c₀₁² + c₁₂² < 1`, degenerate on the circle and indefinite outside
  it, with exact signatures `(3, 0, 0)`, `(2, 0, 1)`, `(2, 1, 0)`
  (`allPlusPath_isPosDef_iff`, `allPlusPath_signature_of_lt/eq/gt`).
- Lean: mixed-sign rigidity is a rank-3 fact. `rank4_mixed_signature_not_rigid`: the
  rank-4 path `(+, +, +, −)` has signature `(3, 1, 0)` at cosines `(1/10, 1/10, 1/10)` and
  `(2, 2, 0)` at `(9/10, 9/10, 1/10)`.
- New general spectral lemmas for any reflection system: a plane on which `B` is positive
  definite gives two positive eigenvalues (`two_le_posEigenCount_of_plane`), positive
  definite forms have positive eigenvalues, and the sign of `det B` gives the parity of the
  number of negative eigenvalues.
- New registry entry `cosine_rank3_signatures` (19 entries). The comparator challenge grows
  from 120 to 132 theorems (none removed); still 28 Lean modules.
- Python: `path3_cosine_signature(c1, c2)`.
- New portal page "Rank 3 with Real Cosines" (the path disk, the triangle angle-sum rule,
  rank-3 rigidity and the rank-4 counterexample, all computed at build time).
- Fixed: the "Real Edge Labels" page was in the navbar but missing from the site's render
  list, so it was never published. A test now checks every navbar page is rendered.
- The dissertation audit page no longer says Appendix B is verified in Lean: the `A_n` sign
  tables, the Appendix A catalog completeness and `|W(Ã₋₄)| = 1920` are Python only.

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
