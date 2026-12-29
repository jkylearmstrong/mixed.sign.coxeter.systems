# A Penner bridge for Aaron Valdivia

This folder and `lean/Bridges/Penner.lean` connect two pieces of work at one small example:

- Aaron D. Valdivia, *Sequences of pseudo-Anosov mapping classes and their asymptotic
  behavior*, [arXiv:1006.4409v3](https://arxiv.org/abs/1006.4409).
- Johnathon Kyle Armstrong, *Principal Elements of Mixed-Sign Coxeter Systems* (FSU, 2012),
  formalized in Lean 4 in this repository.

Both bound a spectral radius by the column sums of a nonnegative integer matrix, and both
contain the matrix `[[2, 1], [1, 1]]`: in the paper as the torus Penner matrix, in the
dissertation as `-(s₀ s₁)` for the rank-2 system `A₂(+,−)[3]` (Example 3.16).

## What the Lean file proves

Everything below is checked by `lake build` with no `sorry` and no new axioms.

| Lean name | Statement |
| :--- | :--- |
| `exists_le_colSum_of_left_eigenvector` | Lemma 2.2: if `M ≥ 0` and `v M = λ v` for some `v ≥ 0`, `v ≠ 0`, then `λ ≤` the column sum of `M` at a largest entry of `v`. |
| `le_of_colSum_le` | The same with one bound `P` on all column sums: `λ ≤ P`. |
| `vecMul_pow_of_left_eigenvector` | `v M = λ v` implies `v Mᵐ = λᵐ v`. |
| `pow_le_of_colSum_pow_le` | If every column sum of `Mᵐ` is at most `P`, then `λᵐ ≤ P` (the matrix step at the end of the proof of Theorem 3.1). |
| `log_le_log_div_of_colSum_pow_le` | Under the same hypotheses with `λ > 0`, `m > 0`: `log λ ≤ log P / m`. |
| `torusPenner_eq_neg_s0A2PM_mul_s1A2PM` | `[[2, 1], [1, 1]] = -(s₀ s₁)` for `A₂(+,−)[3]`. |
| `torusPenner_left_eigenvector` | `(φ, 1)` is a left eigenvector with eigenvalue `φ + 1 = φ²`. |
| `torusPenner_eigenvalue_le_three` | Lemma 2.2 on the torus: `φ² ≤ 3`. |
| `norm_le_of_absColSum_le` | Every complex eigenvalue of any real matrix is at most, in modulus, a bound on its column sums of absolute values. |
| `exists_spectralRadius_le_colSum` | Lemma 2.2 as printed, for every nonnegative matrix: `ρ(M) ≤` some column sum. No eigenvector hypothesis. |
| `spectralRadius_pow_le_of_colSum_pow_le` | If every column sum of `Mᵐ` is at most `P`, then `ρ(M)ᵐ ≤ P`. |
| `log_spectralRadius_le_of_colSum_pow_le` | The same in logarithms: `log ρ(M) ≤ log P / m`. |
| `spectralRadius_torusPenner` | `ρ([[2, 1], [1, 1]]) = φ²`, exactly. |
| `spectralRadius_s0A2PM_mul_s1A2PM` | `ρ(s₀ s₁) = φ²` for `A₂(+,−)[3]`. |

## What it does not prove

- **No surfaces.** There are no train tracks, mapping classes or dilatations here, only
  the matrices. That `[[2, 1], [1, 1]]` is the torus Penner matrix is the paper's input,
  not a theorem of this file.
- **No Perron–Frobenius theorem.** The Mathlib release pinned here defines irreducible and
  primitive matrices (`Mathlib/LinearAlgebra/Matrix/Irreducible/Defs.lean`) but does not prove
  that the spectral radius has a positive eigenvector. The upper bounds do not need it: summing
  over the rows bounds every complex eigenvalue at once. The theorems with an eigenvector
  hypothesis are kept because they follow the paper's own proof.
- **The constant `P` is a hypothesis.** The file does not build the block matrix of Theorem 3.1
  or bound the column sums of its powers.

## Is any of this new to Mathlib?

- **The column-sum bound is not a gap.** With the `ℓ^∞` operator norm
  (`Matrix.linfty_opNorm_def`, the largest row sum), `spectrum.norm_le_norm_of_mem` applied to
  the transpose (`Matrix.spectrum_transpose`) already gives it.
- **Perron–Frobenius is being worked on.** As of 2026-12-29 a series of open Mathlib pull
  requests covers it, among them #39914, #39918, #39919, #39920, #39922, #39923 and #39925.

## Notes on the paper

Theorem 3.1 is stated as `log λ(φ_m) ≍ P / |χ(F_m)|`. The proof derives the
upper bound `log λ(φ_m) ≤ P / m` from the column sums, and Theorem 1.5 pairs it with
Penner's lower bound. The Lean file formalizes that upper-bound step.

## How to run it

```bash
cd lean && lake exe cache get && lake build        # checks Penner.lean with the library
pip install -e .                                   # from the repository root
quarto render valdivia/penner-bridge.qmd           # the walkthrough, with live Python
```

`penner-bridge.qmd` explains each proof line by line (Quarto code annotations) next to
Python cells you can edit. Its section 5 sets a contrasting case beside Lemma 2.2:
Theorem 2.58 of the dissertation, where the Lean proof (`TreeConjugacy.lean`) links orderings
of words by moves, while the printed induction is about conjugacy classes.
`website/lean-side-by-side.qmd` places both examples on a scale from line-by-line to a different
structure. `tests/test_penner_bridge.py` checks that the Lean excerpts of both pages match the
Lean sources, so change them together.

## Related work

Eriko Hironaka, *Mapping classes associated to mixed-sign Coxeter graphs*,
[arXiv:1110.1013](https://arxiv.org/abs/1110.1013), attaches a product of signed Dehn twists on a
surface to a simply-laced mixed-sign Coxeter graph and compares its action on homology with the
Coxeter element, up to sign. The identity `[[2, 1], [1, 1]] = -(s₀ s₁)` proved here is the matrix
side of the smallest case. Nothing from that paper is formalized in this repository.

## Ways to extend it

1. **The family `[[1 + k², k], [k, 1]]`.** It is `-(s₀ s₁)` for `B = [[2, -k], [-k, -2]]`,
   so `k = 2cos(π/m)`. The case `k = 2` (`m = ∞`) has Pell-number powers,
   `a2_pm_inf_pell_powers` in `RankTwo.lean`.
2. **The block matrices of Theorem 3.1.** Write the paper's `Mᵐ`, built from `Y`, `V`, `Z`
   and a cyclic block permutation, as a Lean matrix and bound its column sums, so that the
   constant `P` becomes a theorem. Multiplying out the printed `M` for small `m` gives two
   blocks that the printed `Mᵐ` leaves out: `VZ` in position `(2, 2)` and `Z²` in position
   `(m, 2)`. They do not depend on `m`, so the constant bound stands, with those terms added
   to the list of column sums.
3. **Perron–Frobenius.** Once Mathlib has the theorem, add that `ρ(M)` is itself an eigenvalue
   with a positive eigenvector, which is what identifies it with the dilatation.
