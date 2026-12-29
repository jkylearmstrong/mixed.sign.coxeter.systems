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
* `norm_le_of_absColSum_le`: every complex eigenvalue of any real matrix is at most, in modulus,
  the largest column sum of absolute values. No eigenvector, sign or irreducibility hypothesis.
* `exists_spectralRadius_le_colSum`, `spectralRadius_le_of_colSum_le`,
  `spectralRadius_pow_le_of_colSum_pow_le`, `log_spectralRadius_le_of_colSum_pow_le`: Lemma 2.2
  and the step on p. 9 for the spectral radius of any nonnegative matrix.
* `torusPenner`: the matrix `!![2, 1; 1, 1]` of the Penner map for two curves meeting once on
  the torus. `torusPenner_eq_neg_s0A2PM_mul_s1A2PM` identifies it with `-(s₀ s₁)` for the
  dissertation's `A₂(+,-)[3]` (Example 3.16), and `torusPenner_left_eigenvector` gives its
  eigenvalue `φ + 1 = φ²` with the positive left eigenvector `(φ, 1)`.
* `torusPenner_eigenvalue_le_three`: Lemma 2.2 on this example, `φ² ≤ 3`.
* `spectralRadius_torusPenner`, `spectralRadius_s0A2PM_mul_s1A2PM`: both `torusPenner` and `s₀ s₁`
  have spectral radius exactly `φ²`, using the library's `ReflectionSystem.spectralRadius`.

## What is not here

Nothing here is about train tracks or surfaces. That `spectralRadius M` is itself an eigenvalue
of a nonnegative `M`, with a nonnegative eigenvector, is part of the Perron–Frobenius theorem,
which the pinned Mathlib does not have. The upper bounds do not need it.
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

/-! ### The bound for the spectral radius itself

The eigenvector hypothesis above is not needed for an upper bound. Summing `|∑ j, M i j * v j|`
over `i` bounds every complex eigenvalue of every real matrix by a column sum of absolute
values, so for a nonnegative matrix the spectral radius is at most the largest column sum.
Neither irreducibility nor the Perron–Frobenius theorem is used. -/

/-- If every column sum of absolute values of `M` is at most `P`, then every complex eigenvalue
of `M` has modulus at most `P`. There is no sign or irreducibility hypothesis on `M`. -/
theorem norm_le_of_absColSum_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) {μ : ℂ}
    (hμ : HasEigenC M μ) {P : ℝ} (hP : ∀ j, ∑ i, |M i j| ≤ P) : ‖μ‖ ≤ P := by
  obtain ⟨v, hv, heig⟩ := hμ
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hpos : 0 < ∑ i, ‖v i‖ :=
    Finset.sum_pos' (fun i _ => norm_nonneg _) ⟨k, Finset.mem_univ k, norm_pos_iff.mpr hk⟩
  refine le_of_mul_le_mul_right ?_ hpos
  calc ‖μ‖ * ∑ i, ‖v i‖ = ∑ i, ‖∑ j, (M i j : ℂ) * v j‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← norm_mul]
        exact congrArg norm (congr_fun heig i).symm
    _ ≤ ∑ i, ∑ j, |M i j| * ‖v j‖ := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ = ∑ j, (∑ i, |M i j|) * ‖v j‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j, P * ‖v j‖ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hP j) (norm_nonneg _)
    _ = P * ∑ j, ‖v j‖ := (Finset.mul_sum _ _ _).symm

/-- A complex eigenvalue `μ` of `M` gives the eigenvalue `μ ^ m` of `M ^ m`. -/
theorem hasEigenC_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {μ : ℂ}
    (hμ : HasEigenC M μ) (m : ℕ) : HasEigenC (M ^ m) (μ ^ m) := by
  obtain ⟨v, hv, heig⟩ := hμ
  refine ⟨v, hv, ?_⟩
  have hmap : ((M ^ m).map (↑) : Matrix ι ι ℂ) = (M.map (↑) : Matrix ι ι ℂ) ^ m :=
    map_pow (Complex.ofRealHom.mapMatrix) M m
  rw [hmap]
  clear hmap
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mulVec_mulVec, heig, mulVec_smul, ih, smul_smul, ← pow_succ']

/-- **Lemma 2.2** (Valdivia) for the spectral radius, for every nonnegative matrix: if every
column sum of `M` is at most `P`, then `spectralRadius M ≤ P`. -/
theorem spectralRadius_le_of_colSum_le [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) {P : ℝ} (hP : ∀ j, colSum M j ≤ P) :
    ReflectionSystem.spectralRadius M ≤ P := by
  have hP0 : 0 ≤ P := (Finset.sum_nonneg fun i _ => hM i 0).trans (hP 0)
  refine ReflectionSystem.spectralRadius_le_of_forall M hP0 fun μ hμ =>
    norm_le_of_absColSum_le M hμ fun j => ?_
  simpa only [colSum, abs_of_nonneg (hM _ _)] using hP j

/-- **Lemma 2.2** as printed: the spectral radius is at most the largest column sum. -/
theorem exists_spectralRadius_le_colSum [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) : ∃ j, ReflectionSystem.spectralRadius M ≤ colSum M j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (colSum M) Finset.univ_nonempty
  exact ⟨j, spectralRadius_le_of_colSum_le M hM fun k => hj k (Finset.mem_univ k)⟩

/-- If every column sum of `M ^ m` is at most `P`, then `spectralRadius M ^ m ≤ P`. -/
theorem spectralRadius_pow_le_of_colSum_pow_le [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) {m : ℕ} (hm : 0 < m) {P : ℝ}
    (hP : ∀ j, colSum (M ^ m) j ≤ P) : ReflectionSystem.spectralRadius M ^ m ≤ P := by
  have hMm := pow_nonneg_entries M hM m
  have hP0 : 0 ≤ P := (Finset.sum_nonneg fun i _ => hMm i 0).trans (hP 0)
  have hroot : (P ^ ((m : ℝ)⁻¹)) ^ m = P := Real.rpow_inv_natCast_pow hP0 hm.ne'
  have hle : ReflectionSystem.spectralRadius M ≤ P ^ ((m : ℝ)⁻¹) := by
    refine ReflectionSystem.spectralRadius_le_of_forall M (by positivity) fun μ hμ => ?_
    refine le_of_pow_le_pow_left₀ hm.ne' (by positivity) ?_
    rw [hroot, ← norm_pow]
    refine norm_le_of_absColSum_le (M ^ m) (hasEigenC_pow hμ m) fun j => ?_
    simpa only [colSum, abs_of_nonneg (hMm _ _)] using hP j
  exact (pow_le_pow_left₀ (ReflectionSystem.spectralRadius_nonneg M) hle m).trans_eq hroot

/-- The matrix step at the end of the proof of Theorem 3.1 (p. 9), for the spectral radius:
if every column sum of `M ^ m` is at most `P`, then `log (spectralRadius M) ≤ log P / m`. -/
theorem log_spectralRadius_le_of_colSum_pow_le [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hpos : 0 < ReflectionSystem.spectralRadius M) {m : ℕ}
    (hm : 0 < m) {P : ℝ} (hP : ∀ j, colSum (M ^ m) j ≤ P) :
    Real.log (ReflectionSystem.spectralRadius M) ≤ Real.log P / m := by
  have hlog := Real.log_le_log (pow_pos hpos m) (spectralRadius_pow_le_of_colSum_pow_le M hM hm hP)
  rw [Real.log_pow] at hlog
  rw [le_div_iff₀ (by exact_mod_cast hm)]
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

/-- `φ² = φ + 1` is at most the spectral radius of `torusPenner`; `spectralRadius_torusPenner`
below proves equality. -/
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

/-- Every complex eigenvalue of `torusPenner` is a root of `x² - 3x + 1`. -/
theorem torusPenner_eigen_root {μ : ℂ} (h : HasEigenC torusPenner μ) : μ ^ 2 - 3 * μ + 1 = 0 := by
  obtain ⟨v, hv, heig⟩ := h
  have h0 := congr_fun heig 0
  have h1 := congr_fun heig 1
  simp [torusPenner, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hv1 : v 1 ≠ 0 := by
    intro hz
    apply hv
    ext i
    fin_cases i
    · simpa [hz] using h1
    · exact hz
  refine (mul_eq_zero.mp ?_).resolve_right hv1
  linear_combination (2 - μ) * h1 - h0

/-- **The torus dilatation**: the spectral radius of `torusPenner` is exactly `φ² = φ + 1`. -/
theorem spectralRadius_torusPenner : ReflectionSystem.spectralRadius torusPenner = phi + 1 := by
  have hφ := phi_sq
  have hφ0 := phi_pos
  have hφ1 : 1 < phi := by nlinarith
  refine le_antisymm (ReflectionSystem.spectralRadius_le_of_forall _ (by linarith) fun μ hμ => ?_)
    torusPenner_eigenvalue_le_spectralRadius
  have hroot := torusPenner_eigen_root hμ
  have hc : (phi : ℂ) ^ 2 = phi + 1 := by exact_mod_cast hφ
  have hfac : (μ - ((phi + 1 : ℝ) : ℂ)) * (μ - ((2 - phi : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination hroot - hc
  rcases mul_eq_zero.mp hfac with h | h
  · rw [sub_eq_zero.mp h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  · rw [sub_eq_zero.mp h, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- The same number on the Coxeter side: the principal element `s₀ s₁` of the dissertation's
`A₂(+,-)[3]` (Example 3.16) has spectral radius `φ²`. -/
theorem spectralRadius_s0A2PM_mul_s1A2PM :
    ReflectionSystem.spectralRadius (s0A2PM * s1A2PM) = phi + 1 := by
  have hneg : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℂ}, HasEigenC A μ → HasEigenC (-A) (-μ) := by
    rintro A μ ⟨v, hv, heig⟩
    refine ⟨v, hv, ?_⟩
    have hmap : ((-A).map (↑) : Matrix (Fin 2) (Fin 2) ℂ) = -(A.map (↑)) := by
      ext i j
      simp
    rw [hmap, neg_mulVec, heig, neg_smul]
  rw [← spectralRadius_torusPenner, torusPenner_eq_neg_s0A2PM_mul_s1A2PM]
  have h0 : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      ReflectionSystem.spectralRadius A ≤ ReflectionSystem.spectralRadius (-A) := fun A =>
    ReflectionSystem.spectralRadius_le_of_forall A (ReflectionSystem.spectralRadius_nonneg _)
      fun μ hμ => by simpa using ReflectionSystem.norm_le_spectralRadius (-A) (hneg hμ)
  exact le_antisymm (h0 _) (by simpa using h0 (-(s0A2PM * s1A2PM)))

/-! ### Small benchmarks

Integer facts by `decide`, and uses of the general bound on matrices where the eigenvector
version says nothing directly. -/

example : (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = !![13, 8; 8, 5] := by decide

/-- The third power has column sums `21` and `13`, so `ρ ^ 3 ≤ 21`; in fact `ρ ^ 3 ≈ 17.94`. -/
example : ReflectionSystem.spectralRadius torusPenner ^ 3 ≤ 21 := by
  refine spectralRadius_pow_le_of_colSum_pow_le _ torusPenner_nonneg (by norm_num) fun j => ?_
  fin_cases j <;>
    norm_num [colSum, torusPenner, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- A reducible matrix, outside the Perron–Frobenius setting of the paper. -/
example : ReflectionSystem.spectralRadius !![1, 1; 0, 1] ≤ 2 := by
  refine spectralRadius_le_of_colSum_le _ (fun i j => ?_) fun j => ?_
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases j <;> norm_num [colSum, Fin.sum_univ_two]

end Penner

end MixedSignCoxeter
