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
* `CosineCoxeterGraph.allPlusPath_isPosDef_iff` (and `_isPosSemidefDegenerate_iff`,
  `_isIndefinite_iff`, `_signature_of_lt/eq/gt`): the all-plus rank-3 path is positive
  definite exactly inside the circle `c₀₁² + c₁₂² < 1` (signature `(3, 0, 0)`), degenerate on
  it (`(2, 0, 1)`) and indefinite outside it (`(2, 1, 0)`).
* `CosineCoxeterGraph.rank4_mixed_signature_not_rigid`: rank-3 rigidity does not extend to
  rank 4. The path `(+, +, +, −)` has signature `(3, 1, 0)` at cosines `(1/10, 1/10, 1/10)`
  (`rank4Small_signature`) and `(2, 2, 0)` at `(9/10, 9/10, 1/10)` (`rank4Large_signature`).
* Spectral tools used for these, for any reflection system: `two_le_posEigenCount_of_plane`
  (a positive-definite plane gives two positive eigenvalues), `eigenvalues_pos_of_isPosDef`,
  and the parity of the number of negative eigenvalues from the sign of `det B`.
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


namespace ReflectionSystem

variable {n : ℕ}

/-- `vᵀ B v = ∑ λᵢ yᵢ²` with the explicit (linear) coordinates `y = Uᴴ v`. -/
lemma quadForm_eq_sum_eigenvalues_coord (S : ReflectionSystem n) (v : Fin n → ℝ) :
    quadForm S.B v = ∑ i : Fin n, S.B_isHermitian.eigenvalues i *
      ((star (S.B_isHermitian.eigenvectorUnitary.1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) i ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℝ := S.B_isHermitian.eigenvectorUnitary.1
  have hU : S.B = U * Matrix.diagonal S.B_isHermitian.eigenvalues * star U :=
    S.B_isHermitian.spectral_theorem
  rw [quadForm_eq_dotProduct]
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

/-- If `B` is positive definite on the plane spanned by `u` and `w`, then `B` has at least two
positive eigenvalues. -/
lemma two_le_posEigenCount_of_plane (S : ReflectionSystem n) (u w : Fin n → ℝ)
    (h : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) → 0 < quadForm S.B (α • u + β • w)) :
    2 ≤ S.posEigenCount := by
  set e := S.B_isHermitian.eigenvalues
  set U : Matrix (Fin n) (Fin n) ℝ := S.B_isHermitian.eigenvectorUnitary.1
  have hq := S.quadForm_eq_sum_eigenvalues_coord
  by_contra hlt
  push Not at hlt
  unfold posEigenCount at hlt
  rw [Nat.lt_succ_iff, Finset.card_le_one] at hlt
  -- every positive eigenvalue has the same index `p` (if any)
  by_cases hex : ∃ p, 0 < e p
  · obtain ⟨p, hp⟩ := hex
    have hle : ∀ i, i ≠ p → e i ≤ 0 := by
      intro i hi
      by_contra hpos
      push Not at hpos
      exact hi (hlt i (by simp [e, hpos]) p (by simp [e, hp]))
    set a := ((star U) *ᵥ u) p
    set b := ((star U) *ᵥ w) p
    obtain ⟨α, β, hne, hzero⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α * a + β * b = 0 := by
      by_cases hab : a = 0 ∧ b = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hab.1]⟩
      · refine ⟨b, -a, ?_, by ring⟩
        by_contra hc
        push Not at hc
        exact hab ⟨by simpa using hc.2, hc.1⟩
    have hpos := h α β hne
    rw [hq] at hpos
    have hlin : ((star U) *ᵥ (α • u + β • w)) p = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hzero
    have hnp : ∑ i : Fin n, e i * ((star U) *ᵥ (α • u + β • w)) i ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : i = p
      · subst hi; rw [hlin]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (hle i hi) (sq_nonneg _)
    linarith
  · push Not at hex
    have hpos := h 1 0 (Or.inl one_ne_zero)
    rw [hq] at hpos
    have : ∑ i : Fin n, e i * ((star U) *ᵥ ((1 : ℝ) • u + (0 : ℝ) • w)) i ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hex i) (sq_nonneg _)
    linarith

/-- The product of the eigenvalues is `(-1) ^ q` times a positive number when `B` is
nondegenerate, where `q` is the number of negative eigenvalues. -/
lemma det_eq_neg_one_pow_mul (S : ReflectionSystem n) :
    S.B.det = (-1) ^ S.negEigenCount * ∏ i : Fin n, |S.B_isHermitian.eigenvalues i| := by
  rw [det_eq_prod_eigenvalues', negEigenCount]
  have key : ∀ i, S.B_isHermitian.eigenvalues i =
      (if S.B_isHermitian.eigenvalues i < 0 then -1 else 1) * |S.B_isHermitian.eigenvalues i| :=
    fun i => by
      split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (not_lt.mp h)]; ring
  rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one]

/-- A positive definite form has only positive eigenvalues. -/
lemma eigenvalues_pos_of_isPosDef (S : ReflectionSystem n) (h : S.IsPosDef) (i : Fin n) :
    0 < S.B_isHermitian.eigenvalues i := by
  set U : Matrix (Fin n) (Fin n) ℝ := S.B_isHermitian.eigenvectorUnitary.1
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self S.B_isHermitian.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self S.B_isHermitian.eigenvectorUnitary
  set v := U *ᵥ Pi.single i 1
  have hy : (star U) *ᵥ v = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hv : v ≠ 0 := by
    intro h0
    have := congr_arg (fun w => (star U) *ᵥ w) h0
    simp only [hy, Matrix.mulVec_zero] at this
    have h1 := congr_fun this i
    simp at h1
  have hq := h v hv
  rw [quadForm_eq_sum_eigenvalues_coord, hy] at hq
  simpa [Pi.single_apply, Finset.sum_ite_eq'] using hq

/-- A positive semidefinite form has only nonnegative eigenvalues. -/
lemma eigenvalues_nonneg_of_psd (S : ReflectionSystem n) (h : ∀ v, 0 ≤ quadForm S.B v)
    (i : Fin n) : 0 ≤ S.B_isHermitian.eigenvalues i := by
  set U : Matrix (Fin n) (Fin n) ℝ := S.B_isHermitian.eigenvectorUnitary.1
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self S.B_isHermitian.eigenvectorUnitary
  have hy : (star U) *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hq := h (U *ᵥ Pi.single i 1)
  rw [quadForm_eq_sum_eigenvalues_coord, hy] at hq
  simpa [Pi.single_apply, Finset.sum_ite_eq'] using hq

/-- `det B ≠ 0` means no zero eigenvalue. -/
lemma zeroEigenCount_eq_zero_of_det_ne_zero (S : ReflectionSystem n) (h : S.B.det ≠ 0) :
    S.zeroEigenCount = 0 := by
  unfold zeroEigenCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  apply h
  rw [det_eq_prod_eigenvalues']
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- The sign of `det B` is the parity of the number of negative eigenvalues. -/
lemma even_negEigenCount_of_det_pos (S : ReflectionSystem n) (h : 0 < S.B.det) :
    Even S.negEigenCount := by
  rw [det_eq_neg_one_pow_mul] at h
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h
  have : 0 ≤ ∏ i : Fin n, |S.B_isHermitian.eigenvalues i| :=
    Finset.prod_nonneg fun i _ => abs_nonneg _
  linarith

lemma odd_negEigenCount_of_det_neg (S : ReflectionSystem n) (h : S.B.det < 0) :
    Odd S.negEigenCount := by
  rw [det_eq_neg_one_pow_mul] at h
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  rw [hev.neg_one_pow, one_mul] at h
  have : 0 ≤ ∏ i : Fin n, |S.B_isHermitian.eigenvalues i| :=
    Finset.prod_nonneg fun i _ => abs_nonneg _
  linarith

lemma one_le_posEigenCount_of_quadForm_pos (S : ReflectionSystem n) {v : Fin n → ℝ}
    (hv : 0 < quadForm S.B v) : 1 ≤ S.posEigenCount := by
  obtain ⟨i, hi⟩ := S.exists_eigenvalue_pos_of_quadForm_pos hv
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

lemma one_le_negEigenCount_of_quadForm_neg (S : ReflectionSystem n) {v : Fin n → ℝ}
    (hv : quadForm S.B v < 0) : 1 ≤ S.negEigenCount := by
  obtain ⟨i, hi⟩ := S.exists_eigenvalue_neg_of_quadForm_neg hv
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

end ReflectionSystem

namespace MixedSignCoxeter

namespace CosineCoxeterGraph

open ReflectionSystem

/-! ### The all-plus rank-3 path: a disk of positive-definite cosines -/

section Path3

variable (Γ : CosineCoxeterGraph 3)

/-- The rank-3 path with all signs `+`: node `0 — 1 — 2`, no edge between `0` and `2`. -/
def IsAllPlusPath : Prop := (∀ i, Γ.sign i = Sign.pos) ∧ Γ.cosine 0 2 = 0

/-- For the all-plus path, `vᵀ B v = 2 ((v₀ − c₀₁ v₁)² + (v₂ − c₁₂ v₁)² + (1 − c₀₁² − c₁₂²) v₁²)`. -/
lemma allPlusPath_quadForm (h : Γ.IsAllPlusPath) (v : Fin 3 → ℝ) :
    quadForm Γ.toReflectionSystem.B v =
      2 * ((v 0 - Γ.cosine 0 1 * v 1) ^ 2 + (v 2 - Γ.cosine 1 2 * v 1) ^ 2 +
        (1 - Γ.cosine 0 1 ^ 2 - Γ.cosine 1 2 ^ 2) * v 1 ^ 2) := by
  obtain ⟨hs, h02⟩ := h
  simp only [quadForm, Fin.sum_univ_three, toReflectionSystem_B, toBilinearForm, Matrix.of_apply,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false, hs, Sign.toReal, Γ.cosine_symm 1 0,
    Γ.cosine_symm 2 0, Γ.cosine_symm 2 1, h02]
  ring

private lemma allPlusPath_test (h : Γ.IsAllPlusPath) :
    quadForm Γ.toReflectionSystem.B ![Γ.cosine 0 1, 1, Γ.cosine 1 2] =
      2 * (1 - Γ.cosine 0 1 ^ 2 - Γ.cosine 1 2 ^ 2) := by
  rw [Γ.allPlusPath_quadForm h]
  simp

private lemma allPlusPath_test_ne_zero : ![Γ.cosine 0 1, 1, Γ.cosine 1 2] ≠ 0 := by
  intro h0
  have := congr_fun h0 1
  simp at this

/-- **The disk**: the all-plus rank-3 path is positive definite exactly when
`c₀₁² + c₁₂² < 1`. With `c = 2x − 1` this is the disk inscribed in the unit square. -/
theorem allPlusPath_isPosDef_iff (h : Γ.IsAllPlusPath) :
    Γ.toReflectionSystem.IsPosDef ↔ Γ.cosine 0 1 ^ 2 + Γ.cosine 1 2 ^ 2 < 1 := by
  constructor
  · intro hpd
    have := hpd _ (Γ.allPlusPath_test_ne_zero)
    rw [Γ.allPlusPath_test h] at this
    linarith
  · intro hlt v hv
    rw [Γ.allPlusPath_quadForm h]
    by_cases h1 : v 1 = 0
    · have h02 : v 0 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hv
        funext i
        fin_cases i <;> simp [hc.1, hc.2, h1]
      rw [h1]
      rcases h02 with h0 | h2
      · have := pow_pos (abs_pos.mpr h0) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (v 2)]
      · have := pow_pos (abs_pos.mpr h2) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (v 0)]
    · have := pow_pos (abs_pos.mpr h1) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (v 0 - Γ.cosine 0 1 * v 1), sq_nonneg (v 2 - Γ.cosine 1 2 * v 1),
        mul_pos (sub_pos.mpr hlt) this]

/-- The all-plus rank-3 path is positive semidefinite and degenerate exactly on the circle
`c₀₁² + c₁₂² = 1`. -/
theorem allPlusPath_isPosSemidefDegenerate_iff (h : Γ.IsAllPlusPath) :
    Γ.toReflectionSystem.IsPosSemidefDegenerate ↔ Γ.cosine 0 1 ^ 2 + Γ.cosine 1 2 ^ 2 = 1 := by
  constructor
  · rintro ⟨hpsd, v, hv, hq⟩
    have h1 := hpsd ![Γ.cosine 0 1, 1, Γ.cosine 1 2]
    rw [Γ.allPlusPath_test h] at h1
    by_contra hne
    have hlt : Γ.cosine 0 1 ^ 2 + Γ.cosine 1 2 ^ 2 < 1 := lt_of_le_of_ne (by linarith) hne
    have := (Γ.allPlusPath_isPosDef_iff h).mpr hlt v hv
    linarith
  · intro heq
    refine ⟨fun v => ?_, _, Γ.allPlusPath_test_ne_zero, ?_⟩
    · rw [Γ.allPlusPath_quadForm h]
      have : 1 - Γ.cosine 0 1 ^ 2 - Γ.cosine 1 2 ^ 2 = 0 := by linarith
      rw [this]
      nlinarith [sq_nonneg (v 0 - Γ.cosine 0 1 * v 1), sq_nonneg (v 2 - Γ.cosine 1 2 * v 1)]
    · rw [Γ.allPlusPath_test h]
      linarith

/-- The all-plus rank-3 path is indefinite exactly outside the circle, `c₀₁² + c₁₂² > 1`. -/
theorem allPlusPath_isIndefinite_iff (h : Γ.IsAllPlusPath) :
    Γ.toReflectionSystem.IsIndefinite ↔ 1 < Γ.cosine 0 1 ^ 2 + Γ.cosine 1 2 ^ 2 := by
  constructor
  · rintro ⟨-, v, hv⟩
    by_contra hle
    push Not at hle
    rw [Γ.allPlusPath_quadForm h] at hv
    nlinarith [sq_nonneg (v 0 - Γ.cosine 0 1 * v 1), sq_nonneg (v 2 - Γ.cosine 1 2 * v 1),
      mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (v 1))]
  · intro hgt
    refine ⟨⟨Pi.single 0 1, ?_⟩, ⟨![Γ.cosine 0 1, 1, Γ.cosine 1 2], ?_⟩⟩
    · rw [quadForm_single]; simp [toBilinearForm, h.1, Sign.toReal]
    · rw [Γ.allPlusPath_test h]; linarith

/-- On the plane spanned by `e₀` and `e₂` the all-plus path's form is `2α² + 2β²`. -/
private lemma allPlusPath_plane (h : Γ.IsAllPlusPath) (α β : ℝ) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    0 < quadForm Γ.toReflectionSystem.B (α • Pi.single 0 1 + β • Pi.single 2 1) := by
  rw [Γ.allPlusPath_quadForm h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, sub_zero]
  rcases hαβ with ha | hb
  · have := pow_pos (abs_pos.mpr ha) 2; rw [sq_abs] at this; nlinarith [sq_nonneg β]
  · have := pow_pos (abs_pos.mpr hb) 2; rw [sq_abs] at this; nlinarith [sq_nonneg α]

/-- Signature inside the disk: `(3, 0, 0)`. -/
theorem allPlusPath_signature_of_lt (h : Γ.IsAllPlusPath)
    (hlt : Γ.cosine 0 1 ^ 2 + Γ.cosine 1 2 ^ 2 < 1) :
    Γ.toReflectionSystem.signature = (3, 0, 0) := by
  have hpd := (Γ.allPlusPath_isPosDef_iff h).mpr hlt
  have hpos := Γ.toReflectionSystem.eigenvalues_pos_of_isPosDef hpd
  have e1 : (Finset.univ.filter fun i : Fin 3 =>
      0 < Γ.toReflectionSystem.B_isHermitian.eigenvalues i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => hpos i
  have e2 : (Finset.univ.filter fun i : Fin 3 =>
      Γ.toReflectionSystem.B_isHermitian.eigenvalues i < 0) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_lt.mpr (hpos i).le
  have e3 : (Finset.univ.filter fun i : Fin 3 =>
      Γ.toReflectionSystem.B_isHermitian.eigenvalues i = 0) = ∅ :=
    Finset.filter_false_of_mem fun i _ => (hpos i).ne'
  simp only [signature, posEigenCount, negEigenCount, zeroEigenCount, e1, e2, e3]
  simp

/-- Signature on the circle: `(2, 0, 1)`. -/
theorem allPlusPath_signature_of_eq (h : Γ.IsAllPlusPath)
    (heq : Γ.cosine 0 1 ^ 2 + Γ.cosine 1 2 ^ 2 = 1) :
    Γ.toReflectionSystem.signature = (2, 0, 1) := by
  obtain ⟨hpsd, -⟩ := (Γ.allPlusPath_isPosSemidefDegenerate_iff h).mpr heq
  have hnn := Γ.toReflectionSystem.eigenvalues_nonneg_of_psd hpsd
  have h2 := Γ.toReflectionSystem.two_le_posEigenCount_of_plane _ _ (Γ.allPlusPath_plane h)
  have hdet : Γ.toReflectionSystem.B.det = 0 := by
    rw [toReflectionSystem_B, rank3_det]
    simp only [h.1, Sign.toReal, h.2]
    nlinarith
  have hneg : Γ.toReflectionSystem.negEigenCount = 0 := by
    unfold negEigenCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ => not_lt.mpr (hnn i)
  have hzero : 1 ≤ Γ.toReflectionSystem.zeroEigenCount := by
    rw [det_eq_prod_eigenvalues', Finset.prod_eq_zero_iff] at hdet
    obtain ⟨i, -, hi⟩ := hdet
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsum := Γ.toReflectionSystem.signature_sum
  simp only [signature]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- Signature outside the circle: `(2, 1, 0)`. -/
theorem allPlusPath_signature_of_gt (h : Γ.IsAllPlusPath)
    (hgt : 1 < Γ.cosine 0 1 ^ 2 + Γ.cosine 1 2 ^ 2) :
    Γ.toReflectionSystem.signature = (2, 1, 0) := by
  have h2 := Γ.toReflectionSystem.two_le_posEigenCount_of_plane _ _ (Γ.allPlusPath_plane h)
  have hdet : Γ.toReflectionSystem.B.det < 0 := by
    rw [toReflectionSystem_B, rank3_det]
    simp only [h.1, Sign.toReal, h.2]
    nlinarith
  have hodd := Γ.toReflectionSystem.odd_negEigenCount_of_det_neg hdet
  have hzero := Γ.toReflectionSystem.zeroEigenCount_eq_zero_of_det_ne_zero hdet.ne
  have hsum := Γ.toReflectionSystem.signature_sum
  obtain ⟨k, hk⟩ := hodd
  simp only [signature]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

end Path3

/-! ### Rank 4: mixed-sign rigidity fails -/

section Rank4

/-- The rank-4 path `0 — 1 — 2 — 3` with signs `sign` and cosines `a, b, c` on its edges. -/
noncomputable def path4 (sign : Fin 4 → Sign) (a b c : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) : CosineCoxeterGraph 4 where
  sign := sign
  cosine := fun i j => !![0, a, 0, 0; a, 0, b, 0; 0, b, 0, c; 0, 0, c, 0] i j
  cosine_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  neg_one_le_cosine i j := by fin_cases i <;> fin_cases j <;> simp <;> linarith
  cosine_le_one i j := by fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The sign pattern `(+, +, +, −)`. -/
def plusPlusPlusMinus : Fin 4 → Sign := ![Sign.pos, Sign.pos, Sign.pos, Sign.neg]

/-- `(+, +, +, −)` with cosines `(1/10, 1/10, 1/10)`. -/
noncomputable def rank4Small : CosineCoxeterGraph 4 :=
  path4 plusPlusPlusMinus (1 / 10) (1 / 10) (1 / 10) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- `(+, +, +, −)` with cosines `(9/10, 9/10, 1/10)`. -/
noncomputable def rank4Large : CosineCoxeterGraph 4 :=
  path4 plusPlusPlusMinus (9 / 10) (9 / 10) (1 / 10) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

lemma rank4Small_det : rank4Small.toBilinearForm.det = -9899 / 625 := by
  simp [rank4Small, path4, toBilinearForm, plusPlusPlusMinus, Sign.toReal,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

lemma rank4Large_det : rank4Large.toBilinearForm.det = 6181 / 625 := by
  simp [rank4Large, path4, toBilinearForm, plusPlusPlusMinus, Sign.toReal,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

/-- `(+, +, +, −)` at cosines `(1/10, 1/10, 1/10)` has signature `(3, 1, 0)`. -/
theorem rank4Small_signature : rank4Small.toReflectionSystem.signature = (3, 1, 0) := by
  set S := rank4Small.toReflectionSystem
  have hdet : S.B.det < 0 := by
    rw [toReflectionSystem_B, rank4Small_det]; norm_num
  have h2 : 2 ≤ S.posEigenCount := by
    refine S.two_le_posEigenCount_of_plane (Pi.single 0 1) (Pi.single 2 1) fun α β hαβ => ?_
    simp only [S, quadForm, Fin.sum_univ_four, toReflectionSystem_B, toBilinearForm,
      Matrix.of_apply, rank4Small, path4, plusPlusPlusMinus, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply]
    simp [Sign.toReal]
    rcases hαβ with ha | hb
    · have := pow_pos (abs_pos.mpr ha) 2; rw [sq_abs] at this; nlinarith [sq_nonneg β]
    · have := pow_pos (abs_pos.mpr hb) 2; rw [sq_abs] at this; nlinarith [sq_nonneg α]
  have hodd := S.odd_negEigenCount_of_det_neg hdet
  have hzero := S.zeroEigenCount_eq_zero_of_det_ne_zero hdet.ne
  have hsum := S.signature_sum
  obtain ⟨k, hk⟩ := hodd
  simp only [signature]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- `(+, +, +, −)` at cosines `(9/10, 9/10, 1/10)` has signature `(2, 2, 0)`. -/
theorem rank4Large_signature : rank4Large.toReflectionSystem.signature = (2, 2, 0) := by
  set S := rank4Large.toReflectionSystem
  have hdet : 0 < S.B.det := by
    rw [toReflectionSystem_B, rank4Large_det]; norm_num
  have hp : 1 ≤ S.posEigenCount := S.one_le_posEigenCount_of_quadForm_pos (v := Pi.single 0 1)
    (by rw [quadForm_single]; simp [S, rank4Large, path4, toBilinearForm, plusPlusPlusMinus,
      Sign.toReal])
  have hn : 1 ≤ S.negEigenCount := S.one_le_negEigenCount_of_quadForm_neg (v := Pi.single 3 1)
    (by rw [quadForm_single]; simp [S, rank4Large, path4, toBilinearForm, plusPlusPlusMinus,
      Sign.toReal])
  have hev := S.even_negEigenCount_of_det_pos hdet
  have hzero := S.zeroEigenCount_eq_zero_of_det_ne_zero hdet.ne'
  have hsum := S.signature_sum
  obtain ⟨k, hk⟩ := hev
  simp only [signature]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- **Mixed-sign rigidity fails in rank 4**: two cosine graphs with the same sign pattern
`(+, +, +, −)`, both nondegenerate, with different signatures. Compare
`rank3_mixed_signature`, where the signature depends only on the signs. -/
theorem rank4_mixed_signature_not_rigid :
    ∃ Γ₁ Γ₂ : CosineCoxeterGraph 4, Γ₁.sign = Γ₂.sign ∧
      (∃ i, Γ₁.sign i = Sign.pos) ∧ (∃ j, Γ₁.sign j = Sign.neg) ∧
      Γ₁.toBilinearForm.det ≠ 0 ∧ Γ₂.toBilinearForm.det ≠ 0 ∧
      Γ₁.toReflectionSystem.signature ≠ Γ₂.toReflectionSystem.signature := by
  refine ⟨rank4Small, rank4Large, rfl, ⟨0, rfl⟩, ⟨3, rfl⟩, ?_, ?_, ?_⟩
  · rw [rank4Small_det]; norm_num
  · rw [rank4Large_det]; norm_num
  · rw [rank4Small_signature, rank4Large_signature]; decide

end Rank4

end CosineCoxeterGraph

end MixedSignCoxeter
