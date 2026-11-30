/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixedSignCoxeter.MixedSign
public import MixedSignCoxeter.SpectralClassification
public import MixedSignCoxeter.FiniteReduction

@[expose] public section

/-!
# Cosine-weighted mixed-sign Coxeter graphs

The bilinear form of a mixed-sign Coxeter graph only sees each edge label `m` through
`cos (π / m)`. This file generalizes the graph layer from labels `m : Option ℕ` to arbitrary
edge cosines `c ∈ [-1, 1]`, equivalently edge angles `θ ∈ [0, π]` with `c = cos θ`.
The classical graphs are the special case `θ = π / m` (and `θ = 0` for `m = ∞`), with
`c ∈ [0, 1]`; negative cosines give positive off-diagonal entries `B(e_i, e_j) = -2c`.

Nothing existing changes: `MixedSignCoxeterGraph` keeps its `Option ℕ` weights, and
`MixedSignCoxeterGraph.toCosineGraph` embeds it here with the same bilinear form.

## Main definitions
* `CosineCoxeterGraph n`: node signs plus symmetric edge cosines in `[-1, 1]`.
* `CosineCoxeterGraph.ofAngles`: the graph with edge angles `θ` (`c = cos θ`);
  `ofAngles_cosine_nonneg` for `θ ∈ [0, π / 2]`.
* `labelAngle`: the angle `π / m` of a label (`0` for `∞`).
* `MixedSignCoxeterGraph.toCosineGraph`: the specialization map.

## Main results
* `MixedSignCoxeterGraph.toCosineGraph_toBilinearForm`: the specialization preserves `B`.
* `CosineCoxeterGraph.mixed_sign_infinite`: Corollary 3.18 for cosine graphs.
* `CosineCoxeterGraph.rank3_det`: the determinant of any rank-3 cosine graph (triangle,
  with the path as the case of a zero cosine).
* `CosineCoxeterGraph.rank3_signProd_mul_det_nonneg`: for mixed signs the determinant
  never has the "wrong" sign: `δ₀ δ₁ δ₂ · det B ≥ 0`.
* `CosineCoxeterGraph.rank3_det_eq_zero_iff`: for mixed signs, `det B = 0` exactly when the
  edge between the two nodes `i, j` of the same sign has cosine `±1` and
  `c(j, k) = -δ c(i, j) c(i, k)` (`δ` the sign of `i, j`).
* `CosineCoxeterGraph.rank3_mixed_signature`: every rank-3 mixed-sign cosine graph with
  `det B ≠ 0` has signature `(#plus, #minus, 0)`.
* `CosineCoxeterGraph.rank3_mixed_signature_degenerate`: if `det B = 0` the signature is
  `(1, 1, 1)`.
* `MixedSignCoxeterGraph.rank3_mixed_signature`: the same, for graphs with labels `m : ℕ`.
-/

open Matrix

namespace ReflectionSystem

variable {n : ℕ}

/-- The quadratic form of `S.B` in the eigenbasis: `vᵀ B v = ∑ λᵢ yᵢ²` with `y = Uᵀ v`,
and `y = 0` only for `v = 0`. -/
lemma quadForm_eq_sum_eigenvalues (S : ReflectionSystem n) (v : Fin n → ℝ) :
    ∃ y : Fin n → ℝ, (v ≠ 0 → y ≠ 0) ∧
      quadForm S.B v = ∑ i : Fin n, S.B_isHermitian.eigenvalues i * (y i) ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := S.B_isHermitian.eigenvectorUnitary.1
  have hU : S.B = U * Matrix.diagonal S.B_isHermitian.eigenvalues * star U :=
    S.B_isHermitian.spectral_theorem
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self S.B_isHermitian.eigenvectorUnitary
  refine ⟨(star U) *ᵥ v, fun hv h0 => ?_, ?_⟩
  · apply hv
    have hmul := congr_arg (fun w => U *ᵥ w) h0
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  · rw [quadForm_eq_dotProduct]
    conv_lhs => rw [hU]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hvec : v ᵥ* U = (star U) *ᵥ v := by
      ext j
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.star_apply, star_trivial]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- A vector with `vᵀ B v < 0` forces a negative eigenvalue. -/
lemma exists_eigenvalue_neg_of_quadForm_neg (S : ReflectionSystem n) {v : Fin n → ℝ}
    (hv : quadForm S.B v < 0) : ∃ i, S.B_isHermitian.eigenvalues i < 0 := by
  obtain ⟨y, -, hq⟩ := S.quadForm_eq_sum_eigenvalues v
  by_contra h
  push Not at h
  have : 0 ≤ quadForm S.B v := by
    rw [hq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)
  linarith

/-- A vector with `vᵀ B v > 0` forces a positive eigenvalue. -/
lemma exists_eigenvalue_pos_of_quadForm_pos (S : ReflectionSystem n) {v : Fin n → ℝ}
    (hv : 0 < quadForm S.B v) : ∃ i, 0 < S.B_isHermitian.eigenvalues i := by
  obtain ⟨y, -, hq⟩ := S.quadForm_eq_sum_eigenvalues v
  by_contra h
  push Not at h
  have : quadForm S.B v ≤ 0 := by
    rw [hq]
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (sq_nonneg _)
  linarith

/-- `det B` is the product of the eigenvalues of `B`. -/
lemma det_eq_prod_eigenvalues' (S : ReflectionSystem n) :
    S.B.det = ∏ i : Fin n, S.B_isHermitian.eigenvalues i := by
  rw [S.B_isHermitian.det_eq_prod_eigenvalues]
  simp

/-- The quadratic form on a standard basis vector is the diagonal entry. -/
lemma quadForm_single (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quadForm B (Pi.single i 1) = B i i := by
  simp [quadForm, Pi.single_apply, Finset.sum_ite_eq']

end ReflectionSystem

namespace MixedSignCoxeter

/-! ### Counting the signs of three real numbers -/

section Fin3Counts

/-- Number of positive entries of `e : Fin 3 → ℝ`. -/
private lemma card_pos_fin3 (e : Fin 3 → ℝ) :
    (Finset.univ.filter fun i : Fin 3 => 0 < e i).card =
      (if 0 < e 0 then 1 else 0) + (if 0 < e 1 then 1 else 0) + (if 0 < e 2 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

private lemma card_neg_fin3 (e : Fin 3 → ℝ) :
    (Finset.univ.filter fun i : Fin 3 => e i < 0).card =
      (if e 0 < 0 then 1 else 0) + (if e 1 < 0 then 1 else 0) + (if e 2 < 0 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

private lemma card_zero_fin3 (e : Fin 3 → ℝ) :
    (Finset.univ.filter fun i : Fin 3 => e i = 0).card =
      (if e 0 = 0 then 1 else 0) + (if e 1 = 0 then 1 else 0) + (if e 2 = 0 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

/-- Three reals with a positive one, a negative one, and a negative product are
two positive and one negative. -/
lemma fin3_counts_of_prod_neg (e : Fin 3 → ℝ) (hp : ∃ a, 0 < e a)
    (hprod : e 0 * e 1 * e 2 < 0) :
    (Finset.univ.filter fun i : Fin 3 => 0 < e i).card = 2 ∧
      (Finset.univ.filter fun i : Fin 3 => e i < 0).card = 1 ∧
      (Finset.univ.filter fun i : Fin 3 => e i = 0).card = 0 := by
  rw [card_pos_fin3, card_neg_fin3, card_zero_fin3]
  rcases (lt_trichotomy (e 0) 0 : e 0 < 0 ∨ e 0 = 0 ∨ 0 < e 0) with h0 | h0 | h0 <;>
  rcases (lt_trichotomy (e 1) 0 : e 1 < 0 ∨ e 1 = 0 ∨ 0 < e 1) with h1 | h1 | h1 <;>
  rcases (lt_trichotomy (e 2) 0 : e 2 < 0 ∨ e 2 = 0 ∨ 0 < e 2) with h2 | h2 | h2
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; linarith [(mul_pos (mul_pos_of_neg_of_neg h0 h1) h2)]
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; rw [h1] at hprod; simp at hprod
  · exfalso; linarith [(mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h0 h1) h2)]
  · exfalso; rw [h2] at hprod; simp at hprod
  · rw [ite_eq_right (lt_asymm h0), ite_eq_left h0, ite_eq_right (ne_of_lt h0), ite_eq_left h1, ite_eq_right (lt_asymm h1), ite_eq_right (ne_of_gt h1), ite_eq_left h2, ite_eq_right (lt_asymm h2), ite_eq_right (ne_of_gt h2)]; norm_num
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; rw [h0] at hprod; simp at hprod
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; rw [h0] at hprod; simp at hprod
  · exfalso; rw [h0] at hprod; simp at hprod
  · exfalso; rw [h0] at hprod; simp at hprod
  · exfalso; rw [h0] at hprod; simp at hprod
  · exfalso; linarith [(mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h1) h2)]
  · exfalso; rw [h2] at hprod; simp at hprod
  · rw [ite_eq_left h0, ite_eq_right (lt_asymm h0), ite_eq_right (ne_of_gt h0), ite_eq_right (lt_asymm h1), ite_eq_left h1, ite_eq_right (ne_of_lt h1), ite_eq_left h2, ite_eq_right (lt_asymm h2), ite_eq_right (ne_of_gt h2)]; norm_num
  · exfalso; rw [h1] at hprod; simp at hprod
  · exfalso; rw [h1] at hprod; simp at hprod
  · exfalso; rw [h1] at hprod; simp at hprod
  · rw [ite_eq_left h0, ite_eq_right (lt_asymm h0), ite_eq_right (ne_of_gt h0), ite_eq_left h1, ite_eq_right (lt_asymm h1), ite_eq_right (ne_of_gt h1), ite_eq_right (lt_asymm h2), ite_eq_left h2, ite_eq_right (ne_of_lt h2)]; norm_num
  · exfalso; rw [h2] at hprod; simp at hprod
  · exfalso; linarith [(mul_pos (mul_pos h0 h1) h2)]

/-- Three reals with a negative one, and a positive product, and a positive one are
one positive and two negative. -/
lemma fin3_counts_of_prod_pos (e : Fin 3 → ℝ) (hp : ∃ a, 0 < e a) (hn : ∃ b, e b < 0)
    (hprod : 0 < e 0 * e 1 * e 2) :
    (Finset.univ.filter fun i : Fin 3 => 0 < e i).card = 1 ∧
      (Finset.univ.filter fun i : Fin 3 => e i < 0).card = 2 ∧
      (Finset.univ.filter fun i : Fin 3 => e i = 0).card = 0 := by
  rw [card_pos_fin3, card_neg_fin3, card_zero_fin3]
  rcases (lt_trichotomy (e 0) 0 : e 0 < 0 ∨ e 0 = 0 ∨ 0 < e 0) with h0 | h0 | h0 <;>
  rcases (lt_trichotomy (e 1) 0 : e 1 < 0 ∨ e 1 = 0 ∨ 0 < e 1) with h1 | h1 | h1 <;>
  rcases (lt_trichotomy (e 2) 0 : e 2 < 0 ∨ e 2 = 0 ∨ 0 < e 2) with h2 | h2 | h2
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · rw [ite_eq_right (lt_asymm h0), ite_eq_left h0, ite_eq_right (ne_of_lt h0), ite_eq_right (lt_asymm h1), ite_eq_left h1, ite_eq_right (ne_of_lt h1), ite_eq_left h2, ite_eq_right (lt_asymm h2), ite_eq_right (ne_of_gt h2)]; norm_num
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; rw [h1] at hprod; simp at hprod
  · rw [ite_eq_right (lt_asymm h0), ite_eq_left h0, ite_eq_right (ne_of_lt h0), ite_eq_left h1, ite_eq_right (lt_asymm h1), ite_eq_right (ne_of_gt h1), ite_eq_right (lt_asymm h2), ite_eq_left h2, ite_eq_right (ne_of_lt h2)]; norm_num
  · exfalso; rw [h2] at hprod; simp at hprod
  · exfalso; linarith [(mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h0 h1) h2)]
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; rw [h0] at hprod; simp at hprod
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; rw [h0] at hprod; simp at hprod
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · rw [ite_eq_left h0, ite_eq_right (lt_asymm h0), ite_eq_right (ne_of_gt h0), ite_eq_right (lt_asymm h1), ite_eq_left h1, ite_eq_right (ne_of_lt h1), ite_eq_right (lt_asymm h2), ite_eq_left h2, ite_eq_right (ne_of_lt h2)]; norm_num
  · exfalso; rw [h2] at hprod; simp at hprod
  · exfalso; linarith [(mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0 h1) h2)]
  · exfalso; rw [h1] at hprod; simp at hprod
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; linarith [(mul_neg_of_pos_of_neg (mul_pos h0 h1) h2)]
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith

/-- Three reals with a positive one, a negative one, and a zero product are one of each. -/
lemma fin3_counts_of_prod_zero (e : Fin 3 → ℝ) (hp : ∃ a, 0 < e a) (hn : ∃ b, e b < 0)
    (hprod : e 0 * e 1 * e 2 = 0) :
    (Finset.univ.filter fun i : Fin 3 => 0 < e i).card = 1 ∧
      (Finset.univ.filter fun i : Fin 3 => e i < 0).card = 1 ∧
      (Finset.univ.filter fun i : Fin 3 => e i = 0).card = 1 := by
  rw [card_pos_fin3, card_neg_fin3, card_zero_fin3]
  rcases (lt_trichotomy (e 0) 0 : e 0 < 0 ∨ e 0 = 0 ∨ 0 < e 0) with h0 | h0 | h0 <;>
  rcases (lt_trichotomy (e 1) 0 : e 1 < 0 ∨ e 1 = 0 ∨ 0 < e 1) with h1 | h1 | h1 <;>
  rcases (lt_trichotomy (e 2) 0 : e 2 < 0 ∨ e 2 = 0 ∨ 0 < e 2) with h2 | h2 | h2
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; exact (ne_of_gt (mul_pos (mul_pos_of_neg_of_neg h0 h1) h2)) hprod
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · rw [ite_eq_right (lt_asymm h0), ite_eq_left h0, ite_eq_right (ne_of_lt h0), ite_eq_left h2, ite_eq_right (lt_asymm h2), ite_eq_right (ne_of_gt h2)]; simp [h1]
  · exfalso; exact (ne_of_gt (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h0 h1) h2)) hprod
  · rw [ite_eq_right (lt_asymm h0), ite_eq_left h0, ite_eq_right (ne_of_lt h0), ite_eq_left h1, ite_eq_right (lt_asymm h1), ite_eq_right (ne_of_gt h1)]; simp [h2]
  · exfalso; exact (ne_of_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h0 h1) h2)) hprod
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · rw [ite_eq_right (lt_asymm h1), ite_eq_left h1, ite_eq_right (ne_of_lt h1), ite_eq_left h2, ite_eq_right (lt_asymm h2), ite_eq_right (ne_of_gt h2)]; simp [h0]
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨a, ha⟩ := hp; fin_cases a <;> simp at ha <;> linarith
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · rw [ite_eq_left h1, ite_eq_right (lt_asymm h1), ite_eq_right (ne_of_gt h1), ite_eq_right (lt_asymm h2), ite_eq_left h2, ite_eq_right (ne_of_lt h2)]; simp [h0]
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; exact (ne_of_gt (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h1) h2)) hprod
  · rw [ite_eq_left h0, ite_eq_right (lt_asymm h0), ite_eq_right (ne_of_gt h0), ite_eq_right (lt_asymm h1), ite_eq_left h1, ite_eq_right (ne_of_lt h1)]; simp [h2]
  · exfalso; exact (ne_of_lt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0 h1) h2)) hprod
  · rw [ite_eq_left h0, ite_eq_right (lt_asymm h0), ite_eq_right (ne_of_gt h0), ite_eq_right (lt_asymm h2), ite_eq_left h2, ite_eq_right (ne_of_lt h2)]; simp [h1]
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; exact (ne_of_lt (mul_neg_of_pos_of_neg (mul_pos h0 h1) h2)) hprod
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith
  · exfalso; obtain ⟨b, hb⟩ := hn; fin_cases b <;> simp at hb <;> linarith

end Fin3Counts

/-! ### Cosine-weighted graphs -/

/-- The angle `π / m` of an edge label `m` (`none` is `∞`, with angle `0`). -/
noncomputable def labelAngle : Option ℕ → ℝ
  | none => 0
  | some m => Real.pi / (m : ℝ)

lemma edgeEntry_eq_neg_two_mul_cos_labelAngle (w : Option ℕ) :
    edgeEntry w = -2 * Real.cos (labelAngle w) := by
  cases w <;> simp [edgeEntry, labelAngle]

/-- A labels `m ≥ 2` has angle in `[0, π / 2]`. -/
lemma labelAngle_mem_Icc (w : Option ℕ) (hw : ∀ m, w = some m → 2 ≤ m) :
    0 ≤ labelAngle w ∧ labelAngle w ≤ Real.pi / 2 := by
  cases w with
  | none => exact ⟨le_rfl, by simp [labelAngle]; positivity⟩
  | some m =>
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast hw m rfl
    have hm0 : (0 : ℝ) < m := by linarith
    refine ⟨by simp only [labelAngle]; positivity, ?_⟩
    simp only [labelAngle]
    rw [div_le_div_iff₀ hm0 (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]

/-- A mixed-sign Coxeter graph whose edges carry cosines `c ∈ [-1, 1]` instead of labels.
The classical labels are `c = cos (π / m) ∈ [0, 1]`; `c = 0` is "no edge" (`m = 2`) and
`c = 1` is `m = ∞`. -/
structure CosineCoxeterGraph (n : ℕ) where
  sign : Fin n → Sign
  cosine : Fin n → Fin n → ℝ
  cosine_symm : ∀ i j, cosine i j = cosine j i
  neg_one_le_cosine : ∀ i j, -1 ≤ cosine i j
  cosine_le_one : ∀ i j, cosine i j ≤ 1

namespace CosineCoxeterGraph

variable {n : ℕ}

/-- `B(e_i, e_i) = ±2` and `B(e_i, e_j) = -2 c(i, j)`. -/
noncomputable def toBilinearForm (Γ : CosineCoxeterGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 2 * (Γ.sign i).toReal else -2 * Γ.cosine i j

lemma toBilinearForm_symm (Γ : CosineCoxeterGraph n) : Γ.toBilinearForm.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, toBilinearForm, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, Γ.cosine_symm j i]

lemma toBilinearForm_diag_ne_zero (Γ : CosineCoxeterGraph n) (i : Fin n) :
    Γ.toBilinearForm i i ≠ 0 := by
  simp [toBilinearForm, Sign.toReal_ne_zero]

/-- Every cosine graph is a reflection system. -/
noncomputable def toReflectionSystem (Γ : CosineCoxeterGraph n) : ReflectionSystem n where
  B := Γ.toBilinearForm
  B_symm := Γ.toBilinearForm_symm
  B_diag_ne_zero := Γ.toBilinearForm_diag_ne_zero

@[simp] lemma toReflectionSystem_B (Γ : CosineCoxeterGraph n) :
    Γ.toReflectionSystem.B = Γ.toBilinearForm := rfl

/-- The cosine graph with edge angles `θ(i, j)` (`c = cos θ`). Any real angle works; the
range `θ ∈ [0, π]` already gives every cosine in `[-1, 1]`. -/
noncomputable def ofAngles (sign : Fin n → Sign) (θ : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, θ i j = θ j i) : CosineCoxeterGraph n where
  sign := sign
  cosine i j := Real.cos (θ i j)
  cosine_symm i j := by rw [hsymm]
  neg_one_le_cosine i j := Real.neg_one_le_cos _
  cosine_le_one i j := Real.cos_le_one _

/-- With angles in `[0, π / 2]` (as for the classical labels) every cosine is nonnegative. -/
lemma ofAngles_cosine_nonneg (sign : Fin n → Sign) (θ : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, θ i j = θ j i) (hθ : ∀ i j, 0 ≤ θ i j ∧ θ i j ≤ Real.pi / 2) (i j : Fin n) :
    0 ≤ (ofAngles sign θ hsymm).cosine i j :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ i j).1, Real.pi_pos], (hθ i j).2⟩

/-- **Corollary 3.18 for cosine graphs**: a connected cosine graph with both signs has an
infinite group. -/
theorem mixed_sign_infinite (Γ : CosineCoxeterGraph n)
    (hconn : Γ.toReflectionSystem.IsConnected) (i j : Fin n)
    (hi : Γ.sign i = Sign.pos) (hj : Γ.sign j = Sign.neg) :
    ¬ Finite (ReflectionSystem.W_group Γ.toReflectionSystem) :=
  ReflectionSystem.corollary_3_18_mixed_sign_infinite _ hconn i j
    (by simp [toBilinearForm, hi, Sign.toReal]) (by simp [toBilinearForm, hj, Sign.toReal])

/-! ### Rank 3: the triangle (and the path, as a triangle with a zero cosine) -/

section Rank3

variable (Γ : CosineCoxeterGraph 3)

/-- The determinant of a rank-3 cosine graph:
`det B = 8 (δ₀δ₁δ₂ − δ₀ c₁₂² − δ₁ c₀₂² − δ₂ c₀₁² − 2 c₀₁ c₁₂ c₀₂)`. -/
theorem rank3_det :
    Γ.toBilinearForm.det =
      8 * ((Γ.sign 0).toReal * (Γ.sign 1).toReal * (Γ.sign 2).toReal
        - (Γ.sign 0).toReal * Γ.cosine 1 2 ^ 2
        - (Γ.sign 1).toReal * Γ.cosine 0 2 ^ 2
        - (Γ.sign 2).toReal * Γ.cosine 0 1 ^ 2
        - 2 * Γ.cosine 0 1 * Γ.cosine 1 2 * Γ.cosine 0 2) := by
  rw [Matrix.det_fin_three]
  simp only [toBilinearForm, Matrix.of_apply]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, Γ.cosine_symm 1 0,
    Γ.cosine_symm 2 0, Γ.cosine_symm 2 1]
  ring

/-- Both signs occur. -/
def IsMixed : Prop := (∃ i, Γ.sign i = Sign.pos) ∧ ∃ j, Γ.sign j = Sign.neg

/-- The product `δ₀ δ₁ δ₂` of the node signs. -/
noncomputable def signProd : ℝ := (Γ.sign 0).toReal * (Γ.sign 1).toReal * (Γ.sign 2).toReal

/-- The mixed-sign factorizations, in one statement: `δ₀δ₁δ₂ · det B ≥ 0`.
For one minus sign (on node `k`, with `{i, j}` the other two),
`−det B / 8 = (1 − c_{ij}²)(1 + c_{ik}²) + (c_{jk} + c_{ij} c_{ik})²`, and two minus
signs are the negation. -/
theorem rank3_signProd_mul_det_nonneg (hmix : Γ.IsMixed) :
    0 ≤ Γ.signProd * Γ.toBilinearForm.det := by
  rw [rank3_det, signProd]
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hmix
  have a0 := Γ.neg_one_le_cosine 0 1; have a1 := Γ.cosine_le_one 0 1
  have b0 := Γ.neg_one_le_cosine 1 2; have b1 := Γ.cosine_le_one 1 2
  have c0 := Γ.neg_one_le_cosine 0 2; have c1 := Γ.cosine_le_one 0 2
  set x := Γ.cosine 0 1; set y := Γ.cosine 1 2; set z := Γ.cosine 0 2
  have hx : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hy : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hz : 0 ≤ 1 - z ^ 2 := by nlinarith
  cases h0 : Γ.sign 0 <;> cases h1 : Γ.sign 1 <;> cases h2 : Γ.sign 2 <;>
    simp only [Sign.toReal] <;>
    first
    | (exfalso; fin_cases j <;> simp_all <;> done)
    | (exfalso; fin_cases i <;> simp_all <;> done)
    | nlinarith [mul_nonneg hx (by positivity : (0 : ℝ) ≤ 1 + z ^ 2),
        mul_nonneg hx (by positivity : (0 : ℝ) ≤ 1 + y ^ 2),
        mul_nonneg hy (by positivity : (0 : ℝ) ≤ 1 + x ^ 2),
        mul_nonneg hy (by positivity : (0 : ℝ) ≤ 1 + z ^ 2),
        mul_nonneg hz (by positivity : (0 : ℝ) ≤ 1 + x ^ 2),
        mul_nonneg hz (by positivity : (0 : ℝ) ≤ 1 + y ^ 2),
        sq_nonneg (y + x * z), sq_nonneg (z + x * y), sq_nonneg (x + y * z),
        sq_nonneg (y - x * z), sq_nonneg (z - x * y), sq_nonneg (x - y * z)]

set_option maxHeartbeats 4000000 in
/-- **The degenerate locus**: for mixed signs, `det B = 0` exactly when the edge joining the
two nodes `i, j` of equal sign has cosine `±1` (angle `0` or `π`) and the third node `k`
satisfies `c(j, k) = -δ c(i, j) c(i, k)`, where `δ = ±1` is the sign of `i` and `j`.
With `c(i, j) = 1` this reads `c(j, k) = -c(i, k)` for a plus pair and `c(j, k) = c(i, k)`
for a minus pair. Each case is a segment of cosines. With nonnegative cosines (the
labelled graphs) the plus-pair segment shrinks to the point `c(i, k) = c(j, k) = 0`. -/
theorem rank3_det_eq_zero_iff (hmix : Γ.IsMixed) :
    Γ.toBilinearForm.det = 0 ↔
      ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ Γ.sign i = Γ.sign j ∧ Γ.sign k ≠ Γ.sign i ∧
        (Γ.cosine i j = 1 ∨ Γ.cosine i j = -1) ∧
        Γ.cosine j k = -((Γ.sign i).toReal * Γ.cosine i j * Γ.cosine i k) := by
  rw [rank3_det]
  obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hmix
  have a0 := Γ.neg_one_le_cosine 0 1; have a1 := Γ.cosine_le_one 0 1
  have b0 := Γ.neg_one_le_cosine 1 2; have b1 := Γ.cosine_le_one 1 2
  have c0 := Γ.neg_one_le_cosine 0 2; have c1 := Γ.cosine_le_one 0 2
  have s10 := Γ.cosine_symm 1 0; have s21 := Γ.cosine_symm 2 1
  have s20 := Γ.cosine_symm 2 0
  generalize hxg : Γ.cosine 0 1 = x at *
  generalize hyg : Γ.cosine 1 2 = y at *
  generalize hzg : Γ.cosine 0 2 = z at *
  -- `(1 - p²)(1 + q²) + (r + ε p q)² = 0` forces `p = ±1` and `r = -ε p q`.
  have key : ∀ ε p q r : ℝ, -1 ≤ p → p ≤ 1 →
      ((1 - p ^ 2) * (1 + q ^ 2) + (r + ε * (p * q)) ^ 2 = 0 ↔
        (p = 1 ∨ p = -1) ∧ r = -(ε * (p * q))) := by
    intro ε p q r hp0 hp1
    constructor
    · intro h
      have h1 : 0 ≤ (1 - p ^ 2) * (1 + q ^ 2) := mul_nonneg (by nlinarith) (by positivity)
      have h2 : (r + ε * (p * q)) ^ 2 = 0 := by nlinarith [sq_nonneg (r + ε * (p * q))]
      have h3 : (1 - p ^ 2) * (1 + q ^ 2) = 0 := by nlinarith [sq_nonneg (r + ε * (p * q))]
      have hr : r + ε * (p * q) = 0 := by simpa using h2
      have hp : (p - 1) * (p + 1) = 0 := by
        rcases mul_eq_zero.mp h3 with h | h
        · linear_combination -h
        · nlinarith [sq_nonneg q]
      refine ⟨?_, by linarith⟩
      rcases mul_eq_zero.mp hp with h | h
      · left; linarith
      · right; linarith
    · rintro ⟨hp, rfl⟩
      rcases hp with rfl | rfl <;> ring
  constructor
  · cases h0 : Γ.sign 0 <;> cases h1 : Γ.sign 1 <;> cases h2 : Γ.sign 2 <;>
      simp only [Sign.toReal]
    -- all-plus and all-minus are excluded
    all_goals try first
      | (exfalso; fin_cases j₀ <;> simp_all <;> done)
      | (exfalso; fin_cases i₀ <;> simp_all <;> done)
    -- (+, +, -): equal-sign edge 01, minus node 2
    · intro h
      have e : (8 : ℝ) * (1 * 1 * -1 - 1 * y ^ 2 - 1 * z ^ 2 - -1 * x ^ 2 - 2 * x * y * z) =
          -8 * ((1 - x ^ 2) * (1 + z ^ 2) + (y + 1 * (x * z)) ^ 2) := by ring
      rw [e, mul_eq_zero, or_iff_right (by norm_num), key 1 x z y a0 a1] at h
      exact ⟨0, 1, 2, by decide, by decide, by decide, by simp_all, by simp_all,
        by simpa [hxg, hyg, hzg] using h.1, by simpa [hxg, hyg, hzg, h0, Sign.toReal] using h.2⟩
    -- (+, -, +): equal-sign edge 02, minus node 1
    · intro h
      have e : (8 : ℝ) * (1 * -1 * 1 - 1 * y ^ 2 - -1 * z ^ 2 - 1 * x ^ 2 - 2 * x * y * z) =
          -8 * ((1 - z ^ 2) * (1 + x ^ 2) + (y + 1 * (z * x)) ^ 2) := by ring
      rw [e, mul_eq_zero, or_iff_right (by norm_num), key 1 z x y c0 c1] at h
      exact ⟨0, 2, 1, by decide, by decide, by decide, by simp_all, by simp_all,
        by simpa [hxg, hyg, hzg] using h.1, by simpa [hxg, hyg, hzg, h0, Sign.toReal, s21] using h.2⟩
    -- (+, -, -): equal-sign edge 12, plus node 0
    · intro h
      have e : (8 : ℝ) * (1 * -1 * -1 - 1 * y ^ 2 - -1 * z ^ 2 - -1 * x ^ 2 - 2 * x * y * z) =
          8 * ((1 - y ^ 2) * (1 + x ^ 2) + (z + -1 * (y * x)) ^ 2) := by ring
      rw [e, mul_eq_zero, or_iff_right (by norm_num), key (-1) y x z b0 b1] at h
      exact ⟨1, 2, 0, by decide, by decide, by decide, by simp_all, by simp_all,
        by simpa [hxg, hyg, hzg] using h.1,
        by simpa [hxg, hyg, hzg, h1, Sign.toReal, s20, s10] using h.2⟩
    -- (-, +, +): equal-sign edge 12, minus node 0
    · intro h
      have e : (8 : ℝ) * (-1 * 1 * 1 - -1 * y ^ 2 - 1 * z ^ 2 - 1 * x ^ 2 - 2 * x * y * z) =
          -8 * ((1 - y ^ 2) * (1 + x ^ 2) + (z + 1 * (y * x)) ^ 2) := by ring
      rw [e, mul_eq_zero, or_iff_right (by norm_num), key 1 y x z b0 b1] at h
      exact ⟨1, 2, 0, by decide, by decide, by decide, by simp_all, by simp_all,
        by simpa [hxg, hyg, hzg] using h.1,
        by simpa [hxg, hyg, hzg, h1, Sign.toReal, s20, s10] using h.2⟩
    -- (-, +, -): equal-sign edge 02, plus node 1
    · intro h
      have e : (8 : ℝ) * (-1 * 1 * -1 - -1 * y ^ 2 - 1 * z ^ 2 - -1 * x ^ 2 - 2 * x * y * z) =
          8 * ((1 - z ^ 2) * (1 + x ^ 2) + (y + -1 * (z * x)) ^ 2) := by ring
      rw [e, mul_eq_zero, or_iff_right (by norm_num), key (-1) z x y c0 c1] at h
      exact ⟨0, 2, 1, by decide, by decide, by decide, by simp_all, by simp_all,
        by simpa [hxg, hyg, hzg] using h.1, by simpa [hxg, hyg, hzg, h0, Sign.toReal, s21] using h.2⟩
    -- (-, -, +): equal-sign edge 01, plus node 2
    · intro h
      have e : (8 : ℝ) * (-1 * -1 * 1 - -1 * y ^ 2 - -1 * z ^ 2 - 1 * x ^ 2 - 2 * x * y * z) =
          8 * ((1 - x ^ 2) * (1 + z ^ 2) + (y + -1 * (x * z)) ^ 2) := by ring
      rw [e, mul_eq_zero, or_iff_right (by norm_num), key (-1) x z y a0 a1] at h
      exact ⟨0, 1, 2, by decide, by decide, by decide, by simp_all, by simp_all,
        by simpa [hxg, hyg, hzg] using h.1, by simpa [hxg, hyg, hzg, h0, Sign.toReal] using h.2⟩
  · rintro ⟨i, j, k, hij, hjk, hik, hs, hk, hc1, hc2⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
        not_true_eq_false, hxg, hyg, hzg, s10, s21, s20] at hij hjk hik hs hk hc1 hc2 <;>
      cases h0 : Γ.sign 0 <;> cases h1 : Γ.sign 1 <;> cases h2 : Γ.sign 2 <;>
      simp only [h0, h1, h2, Sign.toReal, reduceCtorEq] at hs hk hc2 ⊢ <;>
      rcases hc1 with rfl | rfl <;> subst hc2 <;> ring

/-- Number of `+` nodes. -/
def posCount : ℕ := (Finset.univ.filter fun i : Fin 3 => Γ.sign i = Sign.pos).card

/-- Number of `−` nodes. -/
def negCount : ℕ := (Finset.univ.filter fun i : Fin 3 => Γ.sign i = Sign.neg).card

private lemma exists_eig_pos (hmix : Γ.IsMixed) :
    ∃ a, 0 < Γ.toReflectionSystem.B_isHermitian.eigenvalues a := by
  obtain ⟨⟨i, hi⟩, -⟩ := hmix
  refine Γ.toReflectionSystem.exists_eigenvalue_pos_of_quadForm_pos (v := Pi.single i 1) ?_
  rw [ReflectionSystem.quadForm_single]
  simp [toBilinearForm, hi, Sign.toReal]

private lemma exists_eig_neg (hmix : Γ.IsMixed) :
    ∃ b, Γ.toReflectionSystem.B_isHermitian.eigenvalues b < 0 := by
  obtain ⟨-, ⟨j, hj⟩⟩ := hmix
  refine Γ.toReflectionSystem.exists_eigenvalue_neg_of_quadForm_neg (v := Pi.single j 1) ?_
  rw [ReflectionSystem.quadForm_single]
  simp [toBilinearForm, hj, Sign.toReal]

private lemma det_eq_eig_prod :
    Γ.toBilinearForm.det =
      Γ.toReflectionSystem.B_isHermitian.eigenvalues 0 *
        Γ.toReflectionSystem.B_isHermitian.eigenvalues 1 *
        Γ.toReflectionSystem.B_isHermitian.eigenvalues 2 := by
  have h := Γ.toReflectionSystem.det_eq_prod_eigenvalues'
  rw [Fin.prod_univ_three] at h
  exact h

/-- **Mixed-sign rigidity in rank 3**: a rank-3 mixed-sign cosine graph with `det B ≠ 0`
has signature `(#plus, #minus, 0)`, whatever its cosines. This covers every rank-3
mixed-sign Coxeter graph (the path is the triangle with one cosine `0`). -/
theorem rank3_mixed_signature (hmix : Γ.IsMixed) (hdet : Γ.toBilinearForm.det ≠ 0) :
    Γ.toReflectionSystem.signature = (Γ.posCount, Γ.negCount, 0) := by
  have hnn := Γ.rank3_signProd_mul_det_nonneg hmix
  have hp := Γ.exists_eig_pos hmix
  have hn := Γ.exists_eig_neg hmix
  have hprod := Γ.det_eq_eig_prod
  obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hmix
  simp only [ReflectionSystem.signature, ReflectionSystem.posEigenCount,
    ReflectionSystem.negEigenCount, ReflectionSystem.zeroEigenCount, posCount, negCount]
  rw [signProd] at hnn
  set e := Γ.toReflectionSystem.B_isHermitian.eigenvalues
  have hcard : ∀ s : Sign,
      (Finset.univ.filter fun i : Fin 3 => Γ.sign i = s).card =
        (if Γ.sign 0 = s then 1 else 0) + (if Γ.sign 1 = s then 1 else 0) +
          (if Γ.sign 2 = s then 1 else 0) := fun s => by
    rw [Finset.card_filter, Fin.sum_univ_three]
  rw [hcard, hcard]
  cases h0 : Γ.sign 0 <;> cases h1 : Γ.sign 1 <;> cases h2 : Γ.sign 2 <;>
    simp only [h0, h1, h2, Sign.toReal] at hnn ⊢ <;>
    first
    | (exfalso; fin_cases j₀ <;> simp_all <;> done)
    | (exfalso; fin_cases i₀ <;> simp_all <;> done)
    | (have hlt : e 0 * e 1 * e 2 < 0 := by
          rw [← hprod]; rcases lt_or_gt_of_ne hdet with h | h
          · exact h
          · exfalso; nlinarith
       obtain ⟨a, b, c⟩ := fin3_counts_of_prod_neg e hp hlt
       simp [a, b, c])
    | (have hgt : 0 < e 0 * e 1 * e 2 := by
          rw [← hprod]; rcases lt_or_gt_of_ne hdet with h | h
          · exfalso; nlinarith
          · exact h
       obtain ⟨a, b, c⟩ := fin3_counts_of_prod_pos e hp hn hgt
       simp [a, b, c])

/-- On the degenerate locus the signature is `(1, 1, 1)`. -/
theorem rank3_mixed_signature_degenerate (hmix : Γ.IsMixed) (hdet : Γ.toBilinearForm.det = 0) :
    Γ.toReflectionSystem.signature = (1, 1, 1) := by
  have hp := Γ.exists_eig_pos hmix
  have hn := Γ.exists_eig_neg hmix
  have hprod := Γ.det_eq_eig_prod
  rw [hdet] at hprod
  obtain ⟨a, b, c⟩ := fin3_counts_of_prod_zero _ hp hn hprod.symm
  simp only [ReflectionSystem.signature, ReflectionSystem.posEigenCount,
    ReflectionSystem.negEigenCount, ReflectionSystem.zeroEigenCount, a, b, c]

end Rank3

end CosineCoxeterGraph

/-! ### Specialization from integer labels -/

namespace MixedSignCoxeterGraph

variable {n : ℕ}

/-- Every mixed-sign Coxeter graph is a cosine graph, with `c(i, j) = cos (π / m(i, j))`. -/
noncomputable def toCosineGraph (Γ : MixedSignCoxeterGraph n) : CosineCoxeterGraph n :=
  CosineCoxeterGraph.ofAngles Γ.sign (fun i j => labelAngle (Γ.weight i j))
    (fun i j => by simp only [Γ.weight_symm i j])

/-- The cosines of a labelled graph lie in `[0, 1]`. -/
lemma toCosineGraph_cosine_nonneg (Γ : MixedSignCoxeterGraph n) (i j : Fin n) :
    0 ≤ Γ.toCosineGraph.cosine i j :=
  CosineCoxeterGraph.ofAngles_cosine_nonneg _ _ _
    (fun i j => labelAngle_mem_Icc _ (Γ.weight_ge_two i j)) i j

/-- The specialization preserves the bilinear form. -/
theorem toCosineGraph_toBilinearForm (Γ : MixedSignCoxeterGraph n) :
    Γ.toCosineGraph.toBilinearForm = Γ.toBilinearForm := by
  ext i j
  simp only [CosineCoxeterGraph.toBilinearForm, toBilinearForm, Matrix.of_apply, toCosineGraph,
    CosineCoxeterGraph.ofAngles, edgeEntry_eq_neg_two_mul_cos_labelAngle]

/-- The specialization preserves the reflection system. -/
theorem toCosineGraph_toReflectionSystem (Γ : MixedSignCoxeterGraph n) :
    Γ.toCosineGraph.toReflectionSystem = Γ.toReflectionSystem := by
  have h := Γ.toCosineGraph_toBilinearForm
  unfold CosineCoxeterGraph.toReflectionSystem toReflectionSystem
  congr

/-- **Mixed-sign rigidity in rank 3, for labelled graphs**: every rank-3 mixed-sign Coxeter
graph with `det B ≠ 0` has signature `(#plus, #minus, 0)`. -/
theorem rank3_mixed_signature (Γ : MixedSignCoxeterGraph 3) (hmix : Γ.toCosineGraph.IsMixed)
    (hdet : Γ.toBilinearForm.det ≠ 0) :
    Γ.toReflectionSystem.signature =
      (Γ.toCosineGraph.posCount, Γ.toCosineGraph.negCount, 0) := by
  rw [← Γ.toCosineGraph_toReflectionSystem]
  exact Γ.toCosineGraph.rank3_mixed_signature hmix (by rwa [Γ.toCosineGraph_toBilinearForm])

end MixedSignCoxeterGraph

end MixedSignCoxeter
