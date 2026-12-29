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
| `torusPenner_eigenvalue_le_spectralRadius` | `φ² ≤ ρ([[2, 1], [1, 1]])` for the library's spectral radius. |

## What it does not prove

- **No surfaces.** There are no train tracks, mapping classes or dilatations here, only
  the matrices. That `[[2, 1], [1, 1]]` is the torus Penner matrix is the paper's input,
  not a theorem of this file.
- **The eigenvector is a hypothesis.** The paper applies Lemma 2.2 to Perron–Frobenius
  matrices. The Mathlib release pinned here defines irreducible and primitive matrices
  (`Mathlib/LinearAlgebra/Matrix/Irreducible/Defs.lean`) but has no Perron–Frobenius
  eigenvector theorem, so the Lean statements assume a nonnegative left eigenvector.
- **The torus spectral radius is bounded below, not computed.** `ρ = φ²` also needs the
  other eigenvalue, `φ⁻²`.

A note on Theorem 3.1: it is stated as `log λ(φ_m) ≍ P / |χ(F_m)|`. The proof derives the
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
Theorem 2.58 of the dissertation, where the Lean proof (`TreeConjugacy.lean`) inducts on
moves between words instead of following the printed induction, whose step from `n` to
`n + 1` is incomplete. `tests/test_penner_bridge.py` checks that its Lean excerpts
match `Penner.lean`, so change both together.

## Ways to extend it

1. **Compute the torus spectral radius** exactly, with
   `ReflectionSystem.spectralRadius_le_of_forall` and the two eigenvalues `φ², φ⁻²`.
2. **The family `[[1 + k², k], [k, 1]]`.** It is `-(s₀ s₁)` for `B = [[2, -k], [-k, -2]]`,
   so `k = 2cos(π/m)`. The case `k = 2` (`m = ∞`) has Pell-number powers,
   `a2_pm_inf_pell_powers` in `RankTwo.lean`.
3. **The block matrices of Theorem 3.1.** Write the paper's `Mᵐ`, built from `Y`, `V`, `Z`
   and a cyclic block permutation, as a Lean matrix and bound its column sums, so that the
   constant `P` becomes a theorem.
4. **Perron–Frobenius.** Once Mathlib has the eigenvector theorem, drop the eigenvector
   hypothesis and state Lemma 2.2 for `ρ(M)` directly.
