/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MixedSignCoxeter.RankTwo
public import MixedSignCoxeter.SpectralClassification

@[expose] public section

/-!
# A bridge to Penner sequences (Valdivia, arXiv:1006.4409v3)

Aaron D. Valdivia, *Sequences of pseudo-Anosov mapping classes and their asymptotic behavior*,
bounds dilatations by the spectral radius of nonnegative transition matrices. This file
formalizes the matrix layer of that argument and meets the dissertation at rank 2.

## Main results

* `exists_le_colSum_of_left_eigenvector`: **Lemma 2.2** of the paper, in the form its proof
  uses. If a nonnegative matrix has a nonnegative, nonzero left eigenvector `v` with
  eigenvalue `λ`, then `λ` is at most some column sum. The paper states it for
  Perron–Frobenius matrices, whose Perron eigenvector is such a `v`.
* `le_of_colSum_le`, `pow_le_of_colSum_pow_le`, `log_le_log_div_of_colSum_pow_le`: the step in
  the proof of Theorem 3.1 (p. 9): if every column sum of `M ^ m` is at most `P`, then
  `λ ^ m ≤ P` and `log λ ≤ log P / m`.
* `torusPenner`: the matrix `!![2, 1; 1, 1]` of the Penner map for two curves meeting once on
  the torus. `torusPenner_eq_neg_s0A2PM_mul_s1A2PM` identifies it with `-(s₀ s₁)` for the
  dissertation's `A₂(+,-)[3]` (Example 3.16), and `torusPenner_left_eigenvector` gives its
  eigenvalue `φ + 1 = φ²` with the positive left eigenvector `(φ, 1)`.
* `torusPenner_eigenvalue_le_three`: Lemma 2.2 on this example, `φ² ≤ 3`.
* `torusPenner_eigenvalue_le_spectralRadius`: `φ² ≤ spectralRadius torusPenner`, using the
  library's `ReflectionSystem.spectralRadius`.

## What is not here

Mathlib does not yet have the Perron–Frobenius theorem (a positive eigenvector at the
spectral radius of an irreducible nonnegative matrix). So the eigenvector is a hypothesis of
the general results, not a conclusion, and `spectralRadius torusPenner` is bounded below but
not computed. Nothing here is about train tracks or surfaces.
-/

open Matrix

namespace MixedSignCoxeter

namespace Penner

variable {n : ℕ}

/-- The `j`-th column sum `∑ i, M i j` of a square matrix. -/
def colSum (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ := ∑ i, M i j

/-- **Lemma 2.2** (Valdivia): if `M` is nonnegative and `v ᵥ* M = λ • v` for a nonnegative,
nonzero `v`, then `λ` is at most the column sum of `M` at a largest entry of `v`. -/
theorem exists_le_colSum_of_left_eigenvector (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) {v : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : v ≠ 0) {lam : ℝ}
    (heig : v ᵥ* M = lam • v) : ∃ j, lam ≤ colSum M j := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hv
    ext i
    exact absurd (Finset.mem_univ i) (by rw [hemp]; simp)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ v hne
  have hvj : 0 < v j := by
    by_contra hle
    apply hv
    ext i
    exact le_antisymm ((hj i (Finset.mem_univ i)).trans (not_lt.mp hle)) (hv0 i)
  refine ⟨j, ?_⟩
  have hcol : ∑ i, v i * M i j = lam * v j := by
    simpa [vecMul, dotProduct] using congr_fun heig j
  have hle : lam * v j ≤ colSum M j * v j := by
    rw [← hcol, colSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (M i j)]
    exact mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i)) (hM i j)
  exact le_of_mul_le_mul_right hle hvj

/-- Lemma 2.2 with a common bound `P` on all column sums. -/
theorem le_of_colSum_le (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    {v : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : v ≠ 0) {lam : ℝ} (heig : v ᵥ* M = lam • v)
    {P : ℝ} (hP : ∀ j, colSum M j ≤ P) : lam ≤ P := by
  obtain ⟨j, hj⟩ := exists_le_colSum_of_left_eigenvector M hM hv0 hv heig
  exact hj.trans (hP j)

/-- Powers of a nonnegative matrix are nonnegative. -/
theorem pow_nonneg_entries (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, 0 ≤ M i j) (m : ℕ) :
    ∀ i j, 0 ≤ (M ^ m) i j := by
  induction m with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hM k j)

/-- A left eigenvector of `M` with eigenvalue `λ` is one of `M ^ m` with eigenvalue `λ ^ m`. -/
theorem vecMul_pow_of_left_eigenvector (M : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    {lam : ℝ} (heig : v ᵥ* M = lam • v) (m : ℕ) : v ᵥ* (M ^ m) = lam ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, heig, smul_smul, ← pow_succ]

/-- The step in the proof of Theorem 3.1 (p. 9): if every column sum of `M ^ m` is at most
`P`, then `λ ^ m ≤ P`. -/
theorem pow_le_of_colSum_pow_le (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    {v : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : v ≠ 0) {lam : ℝ} (heig : v ᵥ* M = lam • v)
    (m : ℕ) {P : ℝ} (hP : ∀ j, colSum (M ^ m) j ≤ P) : lam ^ m ≤ P :=
  le_of_colSum_le (M ^ m) (pow_nonneg_entries M hM m) hv0 hv
    (vecMul_pow_of_left_eigenvector M heig m) hP

/-- The same bound in logarithms, `log λ ≤ log P / m`: the upper bound that the proof of
Theorem 3.1 derives and Theorem 1.5 uses. -/
theorem log_le_log_div_of_colSum_pow_le (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) {v : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : v ≠ 0) {lam : ℝ}
    (heig : v ᵥ* M = lam • v) (hlam : 0 < lam) {m : ℕ} (hm : 0 < m) {P : ℝ}
    (hP : ∀ j, colSum (M ^ m) j ≤ P) : Real.log lam ≤ Real.log P / m := by
  have hpow := pow_le_of_colSum_pow_le M hM hv0 hv heig m hP
  have hlog := Real.log_le_log (pow_pos hlam m) hpow
  rw [Real.log_pow] at hlog
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm']
  linarith

/-! ### The torus example -/

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold phi
  linear_combination h / 4

theorem phi_pos : 0 < phi := by
  unfold phi
  positivity

/-- The transition matrix of the Penner map `T_a ∘ T_b⁻¹` for two curves `a, b` meeting once
on the torus. Its spectral radius is `φ² ≈ 2.618`. -/
def torusPenner : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]

/-- The torus Penner matrix is `-(s₀ s₁)` for the dissertation's `A₂(+,-)[3]` (Example 3.16).
By `a2_pm_3_fibonacci_powers`, its powers are the Fibonacci matrices
`!![F_{2k+1}, F_{2k}; F_{2k}, F_{2k-1}]`. -/
theorem torusPenner_eq_neg_s0A2PM_mul_s1A2PM : torusPenner = -(s0A2PM * s1A2PM) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [torusPenner, s0A2PM, s1A2PM, s0PM, s1PM, mul_apply, Fin.sum_univ_two]

theorem torusPenner_nonneg : ∀ i j, 0 ≤ torusPenner i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [torusPenner]

/-- `(φ, 1)` is a positive left eigenvector of `torusPenner` with eigenvalue `φ + 1 = φ²`. -/
theorem torusPenner_left_eigenvector : ![phi, 1] ᵥ* torusPenner = (phi + 1) • ![phi, 1] := by
  have h := phi_sq
  ext j
  fin_cases j
  · simp [torusPenner, vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination -h
  · simp [torusPenner, vecMul, dotProduct, Fin.sum_univ_two]

theorem torusPenner_colSum_le_three : ∀ j, colSum torusPenner j ≤ 3 := by
  intro j
  fin_cases j <;> norm_num [colSum, torusPenner, Fin.sum_univ_two]

/-- Lemma 2.2 on the torus: the eigenvalue `φ² = φ + 1` is at most the largest column sum, `3`. -/
theorem torusPenner_eigenvalue_le_three : phi + 1 ≤ 3 := by
  refine le_of_colSum_le torusPenner torusPenner_nonneg (v := ![phi, 1]) ?_ ?_
    torusPenner_left_eigenvector torusPenner_colSum_le_three
  · intro i
    fin_cases i
    · exact phi_pos.le
    · norm_num
  · intro h
    have := congr_fun h 1
    simp at this

/-- `torusPenner` is symmetric, so `(φ, 1)` is also a right eigenvector. -/
theorem torusPenner_right_eigenvector : torusPenner *ᵥ ![phi, 1] = (phi + 1) • ![phi, 1] := by
  have h := phi_sq
  ext j
  fin_cases j
  · simp [torusPenner, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -h
  · simp [torusPenner, mulVec, dotProduct, Fin.sum_univ_two]

/-- `φ² = φ + 1` is at most the spectral radius of `torusPenner`. The reverse inequality needs
the other eigenvalue, `φ⁻²`, or Perron–Frobenius. -/
theorem torusPenner_eigenvalue_le_spectralRadius :
    phi + 1 ≤ ReflectionSystem.spectralRadius torusPenner := by
  have hv : (![phi, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congr_fun h 1
    simp at this
  have hE := hasEigenC_of_real hv torusPenner_right_eigenvector
  have h := ReflectionSystem.norm_le_spectralRadius torusPenner hE
  have hpos : 0 ≤ phi + 1 := by linarith [phi_pos]
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at h

end Penner

end MixedSignCoxeter
