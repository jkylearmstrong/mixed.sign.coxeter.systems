# Review and independent verification of v0.0.1

**Release:** [`v0.0.1`](https://github.com/jkylearmstrong/mixed.sign.coxeter.systems/releases/tag/v0.0.1)
(tag commit `99c5ef7`, identical to `main` when this review started).
**Date:** 2026-11-28. **Toolchain:** Lean 4.35.0 (`eb6cafb`), Mathlib `v4.35.0`, as pinned.
**Machine:** Linux x86-64, 4 cores, 15 GiB RAM, no swap, `TMPDIR` on a 60 GiB disk,
bubblewrap 0.9.0 (working, so `lake check` ran in its sandbox, not with
`--inadvisably-no-sandbox`).

This file is the written record for the pull request that carries it. It covers:
the kernel and comparator verification (§1–§2), a review of the changes that went
into v0.0.1 (§3), a point-by-point answer to PR #9 (§4), integration advice for
NUS-Math-Formalization/coxeter and mathlib4 (§5), the dependency-graph question (§6),
and other recommendations (§7).

## 1. Verdicts

| Check | Target | Result |
|---|---|---|
| Clean build from the tag | v0.0.1 | **PASS**: exit 0, 3,662 jobs, as the release claims |
| `sorry` / `admit` / `axiom` audit | v0.0.1 | **PASS**: none in source; every declaration's axioms are a subset of `propext`, `Classical.choice`, `Quot.sound` (from the compiled environment, §6) |
| `lake check`, Lean default kernel | v0.0.1, full closure (430,659 declarations) | **PASS** |
| `leanchecker-paranoid` | same export | **PASS** |
| `lean4lean` | same export | **PASS** (430,656 declarations checked) |
| `con-leche` (`--verified`) | same export | **PASS** (430,659 accepted) |
| `con-ron` (`--verified`) | same export | **PASS** (430,659 accepted) |
| `nanoda` 0.4.19 | same export | **NO VERDICT** (not run to completion): it committed 48 GB or more of memory for this closure. It was stopped on a 15 GB cloud machine and on a 32 GB laptop, swapping, without having rejected anything. See §2.2. |
| `lake comparator` (Lean kernel) | this PR's head: 112 dissertation theorems | **PASS**: "Your solution is okay!", exit 0 |
| `con-leche --compare` (master `4d39834`, built from source) | this PR's head: same challenge | **PASS**: 112 holes justified by the solution, both exports accepted in `--verified` mode |
| `lake build MathlibDraft` | this PR's head | **PASS** (2,810 jobs) |

`lake check --paranoid` as a whole exited 1 only because the nanoda step was killed;
every kernel that completed accepted.

## 2. What was run, and what each step establishes

### 2.1 Clean build of the tag

```bash
git checkout v0.0.1 && cd lean
lake exe cache get        # 9,031 Mathlib files
lake build                # Build completed successfully (3662 jobs). exit 0
```

The job count matches the release notes. 384 warnings, 0 errors (263 unused `simp`
arguments, 42 deprecations, 39 "consider adding `module`" import notes, the rest
linter noise).

### 2.2 `lake check --paranoid` on the tag

`lake check` builds the default target inside a bubblewrap sandbox, exports the
whole closure (Lean core + Mathlib + the 26 project modules) to NDJSON with
`leanexport` (2,809,309,113 bytes here, written in about 3 minutes) and replays the
export through independent kernels, never loading the project's `.olean` files into
its own process. `--paranoid` adds every external checker bundled with the
toolchain. A pass means each kernel re-derived every declaration in the closure from
the export alone and found only the permitted axioms `propext`, `Classical.choice`,
`Quot.sound`.

Timings on this machine: export about 3 minutes; Lean default kernel and
`leanchecker-paranoid` about 20 minutes; `lean4lean` about 15 minutes; `con-leche` and
`con-ron` (2 workers each) about 4 minutes each, peak RSS 3.8 GiB.

**nanoda.** The first attempt (inside `lake check`) was OOM-killed while other jobs
were running. Re-run alone from the preserved export with the same configuration
`lake check` uses (`nat_extension`, `string_extension`, the three standard axioms):
with 4 threads it reached 11 GB in under 2 minutes and was killed; with 1 thread it
reached 13.6 GB and was killed; with 2 threads and 35 GB of swap it held 13.7 GB
resident plus 16.7 GB swapped and made almost no progress, so it was stopped. This is a
resource limit of the checker on a 15 GB machine, not a finding about the proofs.
A second attempt ran on a Windows laptop with 32 GB of RAM (31.4 GB usable), using the same
2.81 GB export of `99c5ef7` and one thread, the lowest memory setting. nanoda committed
48.3 GB (Windows' peak-commit counter read 65.8 GB) against a 24.1 GB peak working set,
so Windows paged the excess to disk: after 90.6 minutes of wall time it had used only
23.9 minutes of CPU, with no output and no rejection. An earlier run on the
same laptop had reached 69.5 minutes before it was terminated from outside (exit
`0x40010004`) when the host session restarted. The run was then stopped by decision, so
**nanoda gives no verdict for v0.0.1**; the earlier estimate here of about 30 GB was too
low. A machine with 64 GB or more should finish it in about an hour from the same export
(`lake check --from-export <file> --paranoid`).

`.github/workflows/lean-verify.yml` therefore gates on Lean's own kernel (`lake check`,
`lake comparator`) and runs the `--paranoid` variants as informational steps.

### 2.3 `lake comparator` and `con-leche --compare`

A kernel replay shows that *some* theorems were proved; it does not show that they
are the theorems the dissertation states. The comparator closes that gap: a
challenge file states each result with `:= by sorry`, a solution file proves the
same names, and the comparator checks the statements are identical, the proofs use
permitted axioms only, and the kernels accept the solution.

**Challenge set.** 112 theorems: every Lean *theorem* named by the 107-statement
index (`original/mixed_sign_coxeter_statements_lean.csv`) or by the registry
(`data/theorems.yml`). Definitions are not challenged; they are the vocabulary the
statements are written in. This review adds `Prop` forms of the two results that
v0.0.1 states as data (`theorem_1_6_tildeAminus_nonempty_iso_D`,
`k_component_nonempty_mulEquiv`), so that Theorem 1.6 (remark) and Corollary 2.46 are
challenged too.

**How the challenge is built (`scripts/maintenance/make_challenge.py`).** v0.0.1 interleaves
definitions and proofs in the same modules, so a challenge cannot import
"definitions only", which is why PR #9 concluded the comparator was blocked until a
refactor. It is not: both `Challenge.lean` and `Solution.lean` import
`MixedSignCoxeter`, and the challenged theorems get fresh names
(`Challenge.<Namespace>__<name>`). The trusted base is the same as after a
definitions/theorems split: Mathlib plus the project definitions the statements
mention. The library proofs the solution cites are part of the solution's export,
so every kernel re-checks them.

Each statement is pretty-printed from the kernel's own type with fully qualified
names and explicit numeric types and coercions, re-parsed, re-elaborated and kept
only if the result is *syntactically identical* (`Expr.eqv`) to the kernel type.
Printings are tried from most to least readable: 101 of 112 round-trip with default
notation, 5 more with explicit numeral types, 1 with explicit coercions, 4 need the
fully explicit `@`-form, and 1 (`evenCycleAdjTwoDefect_complex_eigenvalue_norm_gt_one`,
whose statement embeds `⟨0, by omega⟩`-style proofs) is accepted up to proof
irrelevance. So
`lean/Challenge.lean` is a file a referee can read, and the comparator certifies that
each statement in it is exactly what the library proves.

```bash
python scripts/maintenance/make_challenge.py     # regenerates lean/Challenge.lean, Solution.lean, comparator.json
cd lean && lake build Challenge Solution
lake comparator --paranoid
```

`lake comparator` built `Challenge` and `Solution` in its sandbox, exported both, and
the Lean kernel accepted the solution: "Your solution is okay!" (exit 0).
`con-leche --compare` (from `leanprover/con-leche` master, which has `--compare`; the
binary bundled with Lean 4.35.0 does not) reported "accepted 430776 declarations, 112
axioms justified by the solution". `lake comparator --paranoid` was not run as one
command because its nanoda step needs the same memory as above; its other kernels are
the ones that already accepted the full closure.

### 2.4 Addendum: the v0.0.2 release check

`lean-verify.yml` ran on the `v0.0.2` tag (`1e72c79`) in [run 46223312842](https://github.com/jkylearmstrong/mixed.sign.coxeter.systems/actions/runs/46223312842), on standard 16 GB GitHub runners.

- **`lake comparator --paranoid`: PASS with all six kernels.** The Lean paranoid kernel, `lean4lean`, `nanoda`, `con-leche` (`--verified`), `con-ron` (`--verified`) and Lean's default kernel all accepted the solution for the 113 challenge theorems. The comparator export has 54,212 declarations, small enough for nanoda, which accepted it in 20 s. So **every challenge theorem now has a nanoda verdict.** Only the whole-closure check below lacks one.
- **`lake check`: PASS.** Lean's kernel accepted the whole closure of 430,659 declarations.
- **`lake check --paranoid` on the whole closure:**
  - The Lean paranoid kernel and `lean4lean` accepted it.
  - `nanoda` then exhausted the runner's memory, and the runner shut down (exit 143), so `con-leche` and `con-ron` did not run in that job. They had accepted the v0.0.1 closure (§2.2).
  - The workflow now runs this step under a 12 GB memory cap, so that only nanoda is killed.

## 3. Review of the recent changes (v0.0.1, commits `146c129`..`99c5ef7`)

The 25 commits since 2026-11-15 add the Chapter 2 definitions to Lean (100% of
definitions formalized), move `Basic.lean` to `ReflectionSystem.lean`, add the 11-file
`lean/MathlibDraft/` staging library, the 107-statement CSV with its extraction code
under `original/extraction/`, the TF-IDF statement clustering, the summarized module graph
views and the writeup additions. The Lean is sound (§1); the findings are about
traceability, hygiene and claims.

| # | Finding | Severity | Fixed here |
|---|---|---|---|
| 1 | 62 Lean anchors in the 107-statement CSV pointed at the wrong line or file after the `Basic.lean` → `ReflectionSystem.lean` move (e.g. Def 2.10 `W_group` listed in `FiniteReduction.lean:37`, actually `ReflectionSystem.lean:305`). The CSV was not covered by `sync_theorem_registry.py`, so CI could not catch it. | Medium | Yes: the script now recomputes `lean_file`, `lean_line`, `lean_url` and `mathlib_draft_url` for every row (both CSV copies), and `tests/test_traceability.py` fails on drift. |
| 2 | The Lean module-graph captions are generated from that CSV, so three captions were wrong (e.g. `FiniteReduction.lean` was captioned with Prop 2.17 and Rem 2.49, which live in `ReflectionSystem.lean`). | Low | Yes, regenerated. |
| 3 | `lean/MathlibDraft/` is a `lean_lib` but not a default target and not built in CI, so nothing checked that it compiles. | Medium | Yes: CI now runs `lake build MathlibDraft Challenge Solution`. It builds cleanly (2,810 jobs). |
| 4 | 384 build warnings, including 42 deprecations that will break on the next Mathlib bump. | Low | Yes: all 42 deprecations and all 263 unused `simp` arguments removed; 78 warnings remain (39 are module-system import notes). Build still exits 0 with 3,662 jobs. |
| 5 | README said the general results "are being upstreamed" in 11 mathlib4 PRs; all 11 were closed unmerged on 2026-11-27 (verified through the GitHub search API). The README also linked to `lean-verification.html#mathlib4-upstreaming`, a section that is commented out on the site. | Medium (public claim) | Yes: README and README.qmd now say the PRs were closed pending the Zulip design discussion. |
| 6 | Release notes text is corrupted by shell escaping: `Lean 4 Formalization (\v4.35.0 + Mathlib)` renders a vertical-tab character instead of `v`, `$A_2(-,+)[3]$` lost its opening `$A_2`, and `general-$m$` lost `m$`. | Low | No (release text is edited on GitHub). Suggested text in §7.1. |
| 7 | No step of CI kernel-checks anything: `lake build` trusts the elaborator's own kernel run and the oleans. | Medium | Yes: `.github/workflows/lean-verify.yml` runs `lake check --paranoid` and `lake comparator --paranoid` on every `v*` tag and on demand. |
| 8 | The *statement* of Corollary 1.3 is correct and the CSV has it word for word ("There exists an infinite family of mixed-sign Coxeter systems which are not conjugate to a classical Coxeter system"). The typo is in its printed *proof* (dissertation p. 43), which the CSV also keeps as printed: "a reflection system (W, S, B) is a classical Coxeter system *if and only if it does not satisfy* the Deletion Property" and "by 1.6". It should read "if and only if it satisfies" and cite Theorem 1.2. `scripts/maintenance/audit_statement_extraction.py` confirms the extraction is faithful here and for all 107 items. In Lean, `corollary_1_3_not_conjugate_to_classical` proves the statement as printed (not conjugate to any classical Coxeter system), on top of `corollary_1_3_not_conjugate_to_deletion`. | Erratum (printed proof) | Footnote in the writeup; listed in `original/extraction/README.md`. |
| 9 | Theorem 1.6 (remark) and Corollary 2.46 are stated as `noncomputable def`s (`≃*` data), which no comparator can challenge. | Low | Yes: `Nonempty (… ≃* …)` theorem forms added and wired into the CSV, registry and challenge. |
| 10 | `src/mixed_sign_coxeter/to_do.txt` ships inside the Python package. | Nit | No. |

## 4. PR #9: point-by-point

PR #9 (a verification report from an outside contributor) has no review comments
or inline suggestions on GitHub; its "comments and suggestions" are its own §9
issue list and §11 batches. Status of each:

| PR #9 item | Status after this PR |
|---|---|
| 1. "107 theorems" overstates coverage | The repo itself says "107 dissertation statements" consistently, which is accurate (it is the statement count, not a theorem count). The release notes say "107-statement interactive index", also accurate. No change needed; the corrupted release text (§3 #6) is the real problem. |
| 2. Stale CSV line numbers | Fixed and now CI-enforced (§3 #1). |
| 3. 384 build warnings | 384 → 78; all deprecations gone (§3 #4). |
| 4. `MathlibDraft` not built or checked | Built in CI now (§3 #3). It is not in `lake check`'s default target; see §7.3. |
| 5. `lake check`: no verdict | Ran to completion in the sandbox here; see §1. |
| 6. `lake check --paranoid`: not run | Ran; per-kernel results in §1. |
| 7. Comparator blocked on a defs/theorems split | Not blocked: the fresh-name challenge design in §2.3 needs no refactor. Ran; see §1. PR #9's statement that the bundled `con-leche` lacks `--compare` is correct; `con-leche` master (built from source with Lean 4.36.0) has it, and was used. |
| 8. The 11 mathlib4 PRs were closed | Confirmed: all closed 2026-11-27 13:43–13:44 UTC. README corrected. Next steps in §5.2. |
| 9–10. Re-open order and name-collision checklist | Agreed with the order; refined in §5.2. |
| 11. Keep the mixed-sign core downstream | Agreed. |
| 12. NUS is a port, not a merge | Agreed, and stronger: NUS has had no commits since 2024-05-06 (§5.1). |
| §10 review comments on mathlib4#46497 (wwylele) | Both suggestions implemented in `lean/MathlibDraft/ReflectionSystem.lean`: `reflectionMatrix_eq_one_sub_vecMulVec` (the readable form), `toLin'_reflectionMatrix` (each `s_i` *is* `Module.reflection` with vector `e_i` and functional `v ↦ 2 (Bv)_i / B_ii`, so Mathlib's reflection lemmas transfer), and `glGroup : Subgroup (GL ι K)` with `map_glGroup_eq_group` (the Subgroup-of-GL definition, proved equal to the existing submonoid). |

## 5. Integration tips

### 5.1 NUS-Math-Formalization/coxeter

Checked against a fresh clone on 2026-11-28.

* **It is dormant.** Last commit 2024-05-06 (merge of PR #61). Lean `v4.7.0`,
  Mathlib pinned to the branch `trivial1711-coxeter-groups-all` of a fork. 40 Lean
  files, 230 `sorry`s in 22 of them; the default target imports 5 files.
* **Its useful core already reached Mathlib.** `trivial1711` is Mitchell Lee, who
  co-authored Mathlib's `Mathlib/GroupTheory/Coxeter/{Basic,Matrix,Length,Inversion}.lean`.
  The parts of NUS that are not in Mathlib (Bruhat order, Hecke algebras, KL
  polynomials, reflection orders) are mostly `sorry`.
* **Recommendation: integrate with Mathlib, not NUS.** Use NUS as a reference for
  where the community was heading (exchange via `OrderTwoGen`, strong exchange,
  Bruhat order), not as a dependency. A port to Lean 4.7 would be throwaway work.
* **If you want to contribute to NUS anyway**, the sorry-free material that fills
  its holes is: `ReflectionSystem.reflectionMatrix_*` and `RootPositivity` for
  `GeometricRepresentation.lean` / `Roots.lean` (NUS's `kk` has diagonal `-2`,
  i.e. `kk = -B`; harmless because `reflectionMatrix_neg` shows `B` and `-B` give the
  same reflections), and the Theorem 3.9 presentation argument for `Morphism.lean`'s
  `mapLift` sorries (needs a `List S` ↔ `List (Fin n)` translation).

### 5.2 mathlib4

Mathlib master (checked 2026-11-28, `02a839b`) still has exactly four Coxeter files,
and `Basic.lean`'s TODO still lists: constructing Coxeter groups via the geometric
representation, Matsumoto's theorem, and the classification. `lean/MathlibDraft/`
already proves the first two (`GeometricRep.lean`, `Presentation.lean`). That is the
strongest argument for the work, and it should lead any new proposal.

**Reuse what Mathlib has (the dependency graph shows exactly where).** The project
uses 42 Mathlib Coxeter declarations, almost all in `ClassicalDeletion`,
`ClassicalCoxeterDeletion`, `CoxeterPresentation` and `RootPositivity`
(`CoxeterMatrix.toCoxeterSystem`, `CoxeterSystem.simple`, `wordProd`, `lift`, …).
Concretely:

1. **`CoxeterMatrix` / `CoxeterSystem`.** Keep `CoxeterSystem` as the target of
   every "is a Coxeter group" statement (as `Presentation.lean` does with
   `ofDeletion`/`ofExchange`). Replace the local `altWord` with
   `CoxeterSystem.alternatingWord`, and the local `orderCoxeterMatrix` with the
   draft's `CoxeterSystem.orderCoxeterMatrix`, so there is one copy.
2. **Reflections.** Use `Module.reflection` as the primitive. This PR proves
   `toLin' (reflectionMatrix B i) = Module.reflection …`, so the involution and
   form-preservation lemmas can come from `Mathlib.LinearAlgebra.Reflection` rather
   than from hand-rolled `Finset` sums.
3. **Root systems.** `Mathlib.LinearAlgebra.RootSystem.OfBilinear` defines
   `LinearMap.IsReflective` and its `coroot`; over a field, `e_i` is reflective for
   `Matrix.toBilin' B` exactly when `B i i ≠ 0`, and `reflectionFunctional B i` is that
   coroot. Stating `ReflectionSystem` in those terms (a `LinearMap.BilinForm` plus a
   family of reflective vectors) is the "integration with the rest of Mathlib" the
   closing comment asked for, and it avoids a new structure that competes with
   `RootPairing`.
4. **Groups.** Define the reflection group as a `Subgroup (GL ι K)` (now
   `glGroup`), not a `Submonoid (Matrix ι ι K)` plus a separate `toGL`.
5. **Graphs.** Express the Coxeter diagram as a `SimpleGraph` and use Mathlib's
   `IsAcyclic`/`IsTree` (as `CoxeterElement.lean` does); `BipartiteOddCycles.lean`
   closes a literal TODO in `Mathlib/Combinatorics/SimpleGraph/Bipartite.lean` and is
   the easiest first contribution.
6. **Spectral results.** Use `Matrix.PosDef`/`PosSemidef` and
   `Matrix.IsHermitian.eigenvalues`, as `BipartiteSpectrum.lean` does, not the local
   `FormSpherical`/`signature` predicates.

**Process (what the closing comment asks for).** All 11 PRs were closed by a
maintainer with "this AI code is not ready for mathlib, both in terms of code quality
and also in terms of integrating with the rest of mathlib", after a triage request
for AI-use disclosure. Before opening anything:

1. Reply on the Zulip thread with an AI-use disclosure, the design in points 1–6
   above, and a proposal to start with *one* small PR.
2. First PR: `BipartiteOddCycles` (closes a Mathlib TODO, no new structures, ~100
   lines). Second: the `Module.reflection`-based reflection API. Only then the
   `CoxeterSystem` exchange/deletion → presentation → geometric representation chain,
   which closes the `Basic.lean` TODOs.
3. Keep each PR under ~300 lines, hand-reviewed, with Mathlib naming and
   `Mathlib.*` imports (no `MathlibDraft` imports), and delete each file from
   `MathlibDraft/` once it lands so the copies cannot drift.
4. The mixed-sign material (`MixedSign`, the defect-cycle family, `TildeAminusEvenIso`,
   `SpectralRadius`, `AlternatingSquare`) has no Mathlib analogue; keep it here, on
   top of the upstreamed base.

## 6. Dependency graph: how Python and Lean interact

**Answer to the question.** Python and Lean do not call each other. There is no
`lean-py`, LeanDojo, Pantograph or REPL bridge: the Lean library is checked by
`lake build`, the Python package by `pytest`, and the two meet only through *names*
in three files:

* `original/mixed_sign_coxeter_statements_lean.csv`: dissertation statement → Lean
  declarations;
* `data/theorems.yml`: dissertation result → Lean symbol **and** Python reference
  (the only Lean ↔ Python link);
* `tests/test_lean_sources.py` / `test_traceability.py`: Python tests that read the
  Lean *source text* (no `sorry`, anchors current).

**The suggested tools.**

* **PyCG**: does not run here. The PyPI 0.0.8 wheel is mis-packaged (`PyCG/`
  vs `import pycg`), 0.0.7 needs `pkg_resources` and then fails with
  `ImportManagerError` on Python 3.13, and the GitHub repository is archived and no
  longer builds with pip. The package is 8 modules and ~1,900 lines, so a stdlib
  `ast` pass resolves everything PyCG would (methods via `self`/`cls`, inheritance,
  relative imports, re-exports through `__init__`).
* **result-graph**: I could not find a tool by that name (no package, repository or
  Zulip mention); it may be a hallucinated recommendation. Not needed: the same
  information comes straight from the compiled environment with ~150 lines of Lean.
* **LeanDojo**: built for training-data extraction (tactic states, premises), needs
  its own tracing run of the whole Mathlib closure and pins specific Lean versions.
  Far too heavy for a dependency graph.
* **networkx + pyvis**: networkx is the right exchange format (the output JSON
  loads with `networkx.node_link_graph`). pyvis is a thin wrapper around vis-network
  with no release since 2023; the script writes the vis-network page directly
  instead, which avoids the dependency and lets the page support dark mode, layer
  filters, search and source links.

**What was built.** `python scripts/analysis/dependency_graph.py` merges five layers into one
graph (`assets/dependency_graph.json`, viewer `assets/dependency_graph.html`, linked
from the site's Lean Proofs page):

| Layer | Source | Count |
|---|---|---|
| Dissertation statements | the 107-statement CSV | 107 |
| Registry results (Lean ↔ Python bridges) | `data/theorems.yml` | 18 |
| Lean declarations | `scripts/analysis/DeclGraph.lean`, reading the compiled environment | 563 |
| Mathlib Coxeter API used | same export, `CoxeterSystem.*` / `CoxeterMatrix.*` | 42 |
| Python functions, classes, methods | stdlib `ast` pass over `src/mixed_sign_coxeter/` | 118 |

Lean edges come from the kernel terms (auxiliary `_proof_n`, `match_n`, equation
lemmas are looked through, so edges join the declarations a reader sees). Each Lean
node carries its transitive axioms, so the graph does what result-graph was
supposed to: the script fails if any declaration depends on `sorryAx` or a
non-standard axiom, or if a CSV/registry symbol is missing. Refresh after Lean
changes with `python scripts/analysis/dependency_graph.py --refresh-lean`; CI checks that the
committed outputs match the sources.

## 7. Other thoughts

### 7.1 Suggested release text fix

> **Lean 4 Formalization (v4.35.0 + Mathlib)**: … including the
> $A_2(-,+)[3]$ hyperbolic unit-circle figure and general-$m$ metallic-mean
> recurrence.

Editing the body through the GitHub web editor (not a shell `gh release edit` with
double quotes) avoids the `$`/`\v` escaping that corrupted it.

### 7.2 Making the verification claim precise

The strongest accurate claim (as of v0.0.2) is: "all 113 challenge
theorems in `lean/Challenge.lean` are certified by `lake comparator --paranoid`
with all six bundled kernels (Lean, leanchecker-paranoid, lean4lean, nanoda, con-leche,
con-ron), and the full closure is accepted by five of them (nanoda needs a 64 GB machine
for the full closure); the trusted base is Mathlib plus the definitions in
`lean/MixedSignCoxeter/` that those statements mention." A referee then needs to read
`Challenge.lean` and the definitions it uses, nothing else.

### 7.3 Next steps, in order of value

1. Tag `v0.0.2` after this merges, so `lean-verify.yml` produces a public, reproducible
   kernel and comparator run on GitHub's runners.
2. Add `MathlibDraft` to a second `lake check` run (or make it a default target) so the
   staging library is kernel-checked too.
3. Convert the 26 modules to the module system (`module` + `public import`), which
   clears the remaining 39 import notes and speeds rebuilds.
4. Replace the 4 fully explicit challenge statements with readable ones by adding a
   short `notation`/`abbrev` for the objects they mention (for example the
   `tildeAminus2Tail` word in Theorem 1.2), so that every challenge line reads like the
   dissertation.

## 8. Reproduce

```bash
cd lean
lake exe cache get && lake build
TMPDIR=/big/disk lake check --paranoid
lake build Challenge Solution && TMPDIR=/big/disk lake comparator --paranoid
# con-leche --compare (needs con-leche master, Lean 4.36.0):
lake env leanexport Challenge > challenge.ndjson
lake env leanexport Solution  > solution.ndjson
con-leche --compare challenge.ndjson solution.ndjson
```

Each `lake check`/`comparator` export is about 2.8 GB; give the machine 16 GB of RAM
and put `TMPDIR` on a real disk.
