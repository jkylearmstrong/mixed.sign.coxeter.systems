/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import MixedSignCoxeter.SpectralClassification
public import MixedSignCoxeter.Fidelity
public import MixedSignCoxeter.ParabolicTransfer
public import MixedSignCoxeter.PrincipalSpectra

@[expose] public section

/-!
# Theorem 3.27 for every Coxeter element

`SpectralClassification.lean` proves Theorem 3.27 for the bipartite Coxeter element of a
bipartite graph. Here the graph is any classical Coxeter graph, with odd cycles allowed, and
the Coxeter element is any principal element. The proofs use only that the form has diagonal
`2` and off-diagonal entries `≤ 0`.

## Method

By Theorem 1.1, `w = -U⁻¹ Uᵀ` with `U + Uᵀ = B`, so `λ` is an eigenvalue of `w` iff the pencil
`λ U + Uᵀ` is singular.

* If `B` is positive semidefinite and `(λ U + Uᵀ) v = 0`, then `α = v* U v` satisfies
  `λ α + conj α = 0`, which gives `|λ| = 1`.
* For real `x ≥ 1` the pencil has off-diagonal entries `≤ 0`. Call `x` *positive* if some
  vector `z > 0` has `(x U + Uᵀ) z > 0`. Large `x` are positive, the condition is open, and it
  fails near `x = 1` when `B` has a negative eigenvalue. The pencil is singular at the infimum
  of the ray of positive `x`, and this infimum is an eigenvalue `> 1` of `w`.

## Main results

* `theorem_3_27_general`: Theorem 3.27 for every Coxeter element of every classical graph.
* `theorem_3_28_general`: if the nodes of an induced subgraph are multiplied in the same order,
  an eigenvalue `> 1` of its Coxeter element is at most some real eigenvalue of `w(Γ)`.
* `theorem_3_28_order_counterexample`: without the same order, Theorem 3.28 fails even with `≥`.
-/

open Matrix ReflectionSystem
open scoped ComplexOrder

namespace MixedSignCoxeter

variable {n : ℕ}

/-! ### Real pencils with nonpositive off-diagonal entries -/

/-- Some positive vector has a positive image under `M`. -/
def IsPositivePencil (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ z : Fin n → ℝ, (∀ i, 0 < z i) ∧ ∀ i, 0 < (M *ᵥ z) i

/-- If `M` has off-diagonal entries `≤ 0` and is positive, then `M u ≥ 0` implies `u ≥ 0`. -/
lemma IsPositivePencil.nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPositivePencil M)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ (M *ᵥ u) i) (i : Fin n) :
    0 ≤ u i := by
  obtain ⟨z, hz, hMz⟩ := hM
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => u i / z i) ⟨i, by simp⟩
  set m := u k / z k with hm
  have hge : ∀ j, m * z j ≤ u j := fun j => (le_div_iff₀ (hz j)).mp (hk j (by simp))
  have hkk : m * z k = u k := div_mul_cancel₀ _ (hz k).ne'
  have hm0 : 0 ≤ m := by
    by_contra hneg
    push Not at hneg
    have h1 : (M *ᵥ (u - m • z)) k ≤ 0 := by
      simp only [mulVec, dotProduct]
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hjk : k = j
      · subst hjk; simp [hkk]
      · exact mul_nonpos_of_nonpos_of_nonneg (hoff k j hjk) (by simpa using hge j)
    rw [mulVec_sub, mulVec_smul] at h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    nlinarith [hu k, hMz k]
  exact (mul_nonneg hm0 (hz i).le).trans (hge i)

lemma IsPositivePencil.eq_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPositivePencil M)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) {u : Fin n → ℝ} (hu : M *ᵥ u = 0) : u = 0 := by
  ext i
  refine le_antisymm ?_ (hM.nonneg hoff (by simp [hu]) i)
  have := hM.nonneg hoff (u := -u) (by simp [mulVec_neg, hu]) i
  simpa using this

lemma IsPositivePencil.det_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPositivePencil M)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) : M.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.mpr h
  exact hv (hM.eq_zero hoff h0)

/-- A principal submatrix of a positive matrix with off-diagonal entries `≤ 0` is positive. -/
lemma IsPositivePencil.submatrix {m : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPositivePencil M) (hoff : ∀ i j, i ≠ j → M i j ≤ 0) {f : Fin m → Fin n}
    (hf : Function.Injective f) : IsPositivePencil (M.submatrix f f) := by
  obtain ⟨z, hz, hMz⟩ := hM
  refine ⟨z ∘ f, fun i => hz _, fun i => (hMz (f i)).trans_le ?_⟩
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp]
  rw [← Finset.sum_image (s := Finset.univ) (g := f) (f := fun j => M (f i) j * z j)
    (fun a _ b _ h => hf h)]
  rw [← Finset.sum_add_sum_compl (Finset.univ.image f)]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun j hj => ?_)
  have hne : f i ≠ j := by
    rintro rfl
    simp at hj
  exact mul_nonpos_of_nonpos_of_nonneg (hoff _ _ hne) (hz j).le

/-! ### The pencil `x U + Uᵀ` of a reflection system -/

/-- The pencil `x U + Uᵀ`, singular exactly at the eigenvalues of `w = -U⁻¹ Uᵀ`. -/
noncomputable def pencil (S : ReflectionSystem n) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  x • howlettU S.B + (howlettU S.B)ᵀ

variable (S : ReflectionSystem n)

lemma pencil_one : pencil S 1 = S.B := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [pencil, howlettU_apply, h, h.ne', not_lt.mpr h.le]
  · subst h; simp [pencil, howlettU_apply]
  · simp [pencil, howlettU_apply, h, h.ne', not_lt.mpr h.le, S.B_symm.apply]

lemma pencil_eq (x : ℝ) : pencil S x = S.B + (x - 1) • howlettU S.B := by
  have h : S.B = howlettU S.B + (howlettU S.B)ᵀ := by
    conv_lhs => rw [← pencil_one S, pencil, one_smul]
  rw [pencil, sub_smul, one_smul, ← add_sub_assoc, add_comm S.B, add_sub_assoc]
  congr 1
  exact eq_sub_of_add_eq' h.symm

variable {S}

lemma howlettU_off_nonpos (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) {i j : Fin n} (h : i ≠ j) :
    howlettU S.B i j ≤ 0 := by
  rw [howlettU_apply]
  split_ifs
  · exact hoff i j h
  · exact le_rfl

lemma pencil_off_nonpos (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) {x : ℝ} (hx : 0 ≤ x) (i j : Fin n)
    (h : i ≠ j) : pencil S x i j ≤ 0 := by
  have h1 := howlettU_off_nonpos hoff h
  have h2 := howlettU_off_nonpos hoff h.symm
  simp only [pencil, Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul]
  nlinarith

lemma howlettU_diag (hdiag : ∀ i, S.B i i = 2) (i : Fin n) : howlettU S.B i i = 1 := by
  simp [howlettU_apply, hdiag i]

/-- `U z = 1` has a positive solution `z`. -/
lemma exists_pos_howlettU (hdiag : ∀ i, S.B i i = 2) (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) :
    ∃ z : Fin n → ℝ, (∀ i, 0 < z i) ∧ howlettU S.B *ᵥ z = 1 := by
  have hU : IsUnit (howlettU S.B).det := (howlettU_det_ne_zero S).isUnit
  refine ⟨(howlettU S.B)⁻¹ *ᵥ 1, ?_, by rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]⟩
  set z := (howlettU S.B)⁻¹ *ᵥ (1 : Fin n → ℝ) with hz
  have hz1 : howlettU S.B *ᵥ z = 1 := by rw [hz, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  have key : ∀ k : ℕ, ∀ i : Fin n, n - (i : ℕ) = k → 0 < z i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have h := congrFun hz1 i
      simp only [mulVec, dotProduct, Pi.one_apply] at h
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), howlettU_diag hdiag, one_mul] at h
      have hle : ∑ j ∈ Finset.univ.erase i, howlettU S.B i j * z j ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · simp [howlettU_apply, not_lt.mpr hlt.le, hji.symm]
        · exact mul_nonpos_of_nonpos_of_nonneg (howlettU_off_nonpos hoff hji.symm)
            (ih (n - j) (by have := j.2; have : (i : ℕ) < j := hgt; omega) j rfl).le
      linarith
  exact fun i => key _ i rfl

/-- The pencil is positive for all large `x`. -/
lemma exists_pencil_positive (hdiag : ∀ i, S.B i i = 2) (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x, X ≤ x → IsPositivePencil (pencil S x) := by
  obtain ⟨z, hz, hUz⟩ := exists_pos_howlettU hdiag hoff
  set c : ℝ := ∑ i, |((howlettU S.B)ᵀ *ᵥ z) i| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨c + 1, by linarith, fun x hx => ⟨z, hz, fun i => ?_⟩⟩
  have h1 : |((howlettU S.B)ᵀ *ᵥ z) i| ≤ c :=
    Finset.single_le_sum (f := fun i => |((howlettU S.B)ᵀ *ᵥ z) i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : (pencil S x *ᵥ z) i = x + ((howlettU S.B)ᵀ *ᵥ z) i := by
    simp [pencil, add_mulVec, smul_mulVec, hUz]
  rw [h2]
  have := neg_abs_le (((howlettU S.B)ᵀ *ᵥ z) i)
  linarith

/-- If `B` is not positive semidefinite, the pencil is not positive for `x` near `1`. -/
lemma exists_gap (hdiag : ∀ i, S.B i i = 2) (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0)
    (hB : ¬ S.B.PosSemidef) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ x, 1 ≤ x → IsPositivePencil (pencil S x) → 1 + θ < x := by
  obtain ⟨θ, hθ, u, hu, hBu⟩ := exists_eigen_neg_of_not_posSemidef S.B
    (isHermitian_of_transpose_eq S.B_symm) hB
  refine ⟨-θ, by linarith, fun x hx => ?_⟩
  rintro ⟨z, hz, hMz⟩
  by_contra hcon
  push Not at hcon
  -- `B |u| ≤ θ |u|`
  have hsub : ∀ i, (S.B *ᵥ fun j => |u j|) i ≤ θ * |u i| := by
    intro i
    have h := congrFun hBu i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag] at h ⊢
    have h1 : ∑ j ∈ Finset.univ.erase i, S.B i j * |u j| =
        -∑ j ∈ Finset.univ.erase i, |S.B i j * u j| := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [abs_mul, abs_of_nonpos (hoff i j (Finset.ne_of_mem_erase hj).symm)]
      ring
    have h2 := Finset.abs_sum_le_sum_abs (fun j => S.B i j * u j) (Finset.univ.erase i)
    have h3 : ∑ j ∈ Finset.univ.erase i, S.B i j * u j = (θ - 2) * u i := by linarith
    rw [h3, abs_mul, abs_of_neg (by linarith : θ - 2 < 0)] at h2
    rw [h1]
    linarith
  have hUt : ∀ i, ((howlettU S.B)ᵀ *ᵥ fun j => |u j|) i ≤ |u i| := by
    intro i
    simp only [mulVec, dotProduct, transpose_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), howlettU_diag hdiag, one_mul]
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun j hj => ?_)
    exact mul_nonpos_of_nonpos_of_nonneg
      (howlettU_off_nonpos hoff (Finset.ne_of_mem_erase hj)) (abs_nonneg _)
  have hpos : 0 < (fun j => |u j|) ⬝ᵥ (pencil S x *ᵥ z) := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
    refine Finset.sum_pos' (fun i _ => mul_nonneg (abs_nonneg _) (hMz i).le)
      ⟨k, Finset.mem_univ k, mul_pos (abs_pos.mpr hk) (hMz k)⟩
  have hneg : (fun j => |u j|) ⬝ᵥ (pencil S x *ᵥ z) ≤ 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, pencil_eq, transpose_add, transpose_smul,
      S.B_symm, add_mulVec, smul_mulVec]
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg ?_ (hz i).le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hsub i
    have h2 := mul_le_mul_of_nonneg_left (hUt i) (by linarith : 0 ≤ x - 1)
    have h3 : (θ + (x - 1)) * |u i| ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
    linarith
  linarith

lemma continuous_pencil : Continuous (pencil S) := by
  unfold pencil
  fun_prop

/-- The threshold `x₀ > 1`: the pencil is positive above `x₀` and singular at `x₀`. -/
theorem exists_threshold (hdiag : ∀ i, S.B i i = 2) (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0)
    (hB : ¬ S.B.PosSemidef) :
    ∃ x₀ : ℝ, 1 < x₀ ∧ (∀ x, x₀ < x → IsPositivePencil (pencil S x)) ∧
      (pencil S x₀).det = 0 := by
  obtain ⟨X, hX1, hX⟩ := exists_pencil_positive hdiag hoff
  obtain ⟨θ, hθ, hgap⟩ := exists_gap hdiag hoff hB
  set T : Set ℝ := {x | 1 ≤ x ∧ ∀ y, x ≤ y → IsPositivePencil (pencil S y)} with hT
  have hXT : X ∈ T := ⟨hX1, hX⟩
  have hlow : ∀ x ∈ T, 1 + θ ≤ x := fun x hx => (hgap x hx.1 (hx.2 x le_rfl)).le
  have hbdd : BddBelow T := ⟨1 + θ, hlow⟩
  have hx0 : 1 + θ ≤ sInf T := le_csInf ⟨X, hXT⟩ hlow
  have habove : ∀ x, sInf T < x → IsPositivePencil (pencil S x) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨X, hXT⟩ hx
    exact hy.2 x hyx.le
  refine ⟨sInf T, by linarith, habove, ?_⟩
  set x₀ := sInf T with hx₀
  -- the pencil is not positive at `x₀`, since positivity is an open condition
  have hnot : ¬ IsPositivePencil (pencil S x₀) := by
    rintro ⟨z, hz, hMz⟩
    have hev : ∀ᶠ x in nhds x₀, ∀ i, 0 < (pencil S x *ᵥ z) i := by
      rw [Filter.eventually_all]
      intro i
      have hc : Continuous fun x => (pencil S x *ᵥ z) i :=
        (continuous_apply i).comp (continuous_pencil.matrix_mulVec continuous_const)
      exact hc.continuousAt.eventually (lt_mem_nhds (hMz i))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set δ := min (ε / 2) θ with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) hθ
    have hmem : x₀ - δ ∈ T := by
      refine ⟨by have := min_le_right (ε / 2) θ; linarith, fun y hy => ?_⟩
      rcases lt_or_ge x₀ y with h | h
      · exact habove y h
      · refine ⟨z, hz, hball ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        have := min_le_left (ε / 2) θ
        linarith
    have := csInf_le hbdd hmem
    linarith
  by_contra hdet
  apply hnot
  -- `z x = (x U + Uᵀ)⁻¹ 1` is continuous at `x₀` and nonnegative above `x₀`
  let z : ℝ → Fin n → ℝ := fun x => (pencil S x).det⁻¹ • ((pencil S x).adjugate *ᵥ 1)
  have hsolve : ∀ x, (pencil S x).det ≠ 0 → pencil S x *ᵥ z x = 1 := by
    intro x hx
    simp only [z]
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
      inv_mul_cancel₀ hx, one_smul]
  have hcont : ContinuousAt z x₀ :=
    (continuous_pencil.matrix_det.continuousAt.inv₀ hdet).smul
      (continuous_pencil.matrix_adjugate.matrix_mulVec continuous_const).continuousAt
  have hz0 : ∀ i, 0 ≤ z x₀ i := by
    intro i
    have h1 : Filter.Tendsto (fun x => z x i) (nhdsWithin x₀ (Set.Ioi x₀)) (nhds (z x₀ i)) :=
      ((continuous_apply i).continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
    have hP := habove x hx
    have hx1 : (0 : ℝ) ≤ x := by have : x₀ < x := hx; linarith
    have hoffx := pencil_off_nonpos hoff hx1
    exact hP.nonneg hoffx (fun j => by rw [hsolve x (hP.det_ne_zero hoffx)]; simp) i
  refine ⟨z x₀, fun i => ?_, fun i => by rw [hsolve x₀ hdet]; simp⟩
  have h := congrFun (hsolve x₀ hdet) i
  simp only [mulVec, dotProduct, Pi.one_apply] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have hle : ∑ j ∈ Finset.univ.erase i, pencil S x₀ i j * z x₀ j ≤ 0 :=
    Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
      (pencil_off_nonpos hoff (by linarith) i j (Finset.ne_of_mem_erase hj).symm) (hz0 j)
  have hii : pencil S x₀ i i = x₀ + 1 := by
    simp only [pencil, Matrix.add_apply, Matrix.smul_apply, transpose_apply, howlettU_diag hdiag,
      smul_eq_mul, mul_one]
  rw [hii] at h
  by_contra hneg
  have : z x₀ i = 0 := le_antisymm (not_lt.mp hneg) (hz0 i)
  rw [this] at h
  linarith

/-! ### Eigenvalues of `w` and the pencil -/

/-- `λ` is an eigenvalue of `w` iff `λ U + Uᵀ` has a kernel over `ℂ`. -/
lemma hasEigenC_principalElement_iff (lam : ℂ) :
    HasEigenC S.principalElement lam ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧
      lam • ((howlettU S.B).map (↑) *ᵥ v) + ((howlettU S.B).map (↑) : Matrix _ _ ℂ)ᵀ *ᵥ v = 0 := by
  let F : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hU : IsUnit (howlettU S.B).det := (howlettU_det_ne_zero S).isUnit
  have hinv : F (howlettU S.B)⁻¹ * F (howlettU S.B) = 1 := by
    rw [← map_mul, nonsing_inv_mul _ hU, map_one]
  have hmul : F (howlettU S.B) * F S.principalElement = -(F (howlettU S.B))ᵀ := by
    rw [← map_mul, howlett_U_mul_principalElement, map_neg]
    rfl
  refine exists_congr fun v => and_congr_right fun _ => ?_
  change F S.principalElement *ᵥ v = lam • v ↔
    lam • (F (howlettU S.B) *ᵥ v) + (F (howlettU S.B))ᵀ *ᵥ v = 0
  constructor
  · intro h
    rw [← mulVec_smul, ← h, mulVec_mulVec, hmul, neg_mulVec, neg_add_cancel]
  · intro h
    have h1 : F (howlettU S.B) *ᵥ (F S.principalElement *ᵥ v) =
        F (howlettU S.B) *ᵥ (lam • v) := by
      rw [mulVec_mulVec, hmul, neg_mulVec, mulVec_smul]
      exact (eq_neg_of_add_eq_zero_left h).symm
    have h2 := congrArg (F (howlettU S.B)⁻¹ *ᵥ ·) h1
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, hinv] using h2

/-- A real `x` is an eigenvalue of `w` iff the pencil is singular at `x`. -/
lemma hasEigenC_real_iff (x : ℝ) :
    HasEigenC S.principalElement (x : ℂ) ↔ (pencil S x).det = 0 := by
  let F : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hF : F (pencil S x) =
      (x : ℂ) • F (howlettU S.B) + (F (howlettU S.B))ᵀ := by
    simp only [pencil, map_add, F]
    congr 1
    · ext i j
      simp only [RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
      rfl
  have hd : (F (pencil S x)).det = ((pencil S x).det : ℂ) := (RingHom.map_det _ _).symm
  rw [hasEigenC_principalElement_iff, ← Complex.ofReal_eq_zero, ← hd,
    ← exists_mulVec_eq_zero_iff, hF]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [add_mulVec, smul_mulVec]
  rfl

/-- If `B ≥ 0`, an eigenvalue of `w` has modulus `1`, and `1` occurs only if `B` is singular. -/
lemma norm_eq_one_of_posSemidef (hB : S.B.PosSemidef) {lam : ℂ}
    (h : HasEigenC S.principalElement lam) : ‖lam‖ = 1 := by
  rw [hasEigenC_principalElement_iff] at h
  obtain ⟨v, hv, h⟩ := h
  set Uc : Matrix (Fin n) (Fin n) ℂ := (howlettU S.B).map (↑) with hUc
  have hBc : Uc + Ucᵀ = S.B.map (↑) := by
    have := pencil_one S
    rw [← this]
    ext i j
    simp [Uc, pencil]
  have hpsd : (S.B.map (↑) : Matrix (Fin n) (Fin n) ℂ).PosSemidef := by
    obtain ⟨m, C, hC⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hB
    have : (S.B.map (↑) : Matrix (Fin n) (Fin n) ℂ) =
        ∑ k, vecMulVec (fun i => (C k i : ℂ)) (star fun i => (C k i : ℂ)) := by
      rw [hC]
      ext i j
      simp [Matrix.sum_apply, vecMulVec_apply]
    rw [this]
    exact posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star _
  set α : ℂ := star v ⬝ᵥ (Uc *ᵥ v) with hα
  have hconj : star v ⬝ᵥ (Ucᵀ *ᵥ v) = star α := by
    have hstar : Ucᴴ = Ucᵀ := by ext i j; simp [Uc, conjTranspose_apply]
    rw [← hstar, hα, star_dotProduct, star_mulVec, ← dotProduct_mulVec]
    simp
  have h1 : lam * α + star α = 0 := by
    have := congrArg (star v ⬝ᵥ ·) h
    simpa [dotProduct_add, dotProduct_smul, hconj, ← hα] using this
  by_cases h0 : α = 0
  · -- `v` is in the kernel of `B`, and `λ = 1`
    have hker : (S.B.map (↑) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = 0 := by
      refine hpsd.dotProduct_mulVec_zero_iff.mp ?_
      rw [← hBc, add_mulVec, dotProduct_add, hconj, ← hα, h0]
      simp
    rw [← hBc, add_mulVec] at hker
    have h2 : (lam - 1) • (Uc *ᵥ v) = 0 := by
      rw [sub_smul, one_smul, eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left hker,
        sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · rw [sub_eq_zero.mp h3]; simp
    · exfalso
      apply hv
      have hdet : Uc.det ≠ 0 := by
        have : Uc.det = ((howlettU S.B).det : ℂ) :=
          (RingHom.map_det Complex.ofRealHom (howlettU S.B)).symm
        rw [this]
        exact_mod_cast howlettU_det_ne_zero S
      by_contra hv'
      exact hdet (exists_mulVec_eq_zero_iff.mp ⟨v, hv', h3⟩)
  · have h2 : ‖lam‖ * ‖α‖ = ‖α‖ := by
      rw [← norm_mul, eq_neg_of_add_eq_zero_left h1, norm_neg, norm_star]
    have h3 : 0 < ‖α‖ := norm_pos_iff.mpr h0
    exact mul_right_cancel₀ h3.ne' (by rw [h2, one_mul])

/-! ### Theorem 3.27 -/

lemma qf_diag_two (hdiag : ∀ i, S.B i i = 2) (i : Fin n) : qf S.B (Pi.single i 1) = 2 := by
  simp [qf, hdiag]

lemma formSpherical_iff : FormSpherical S.B ↔ S.B.PosDef := by
  have hh := isHermitian_of_transpose_eq S.B_symm
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · intro h; exact ⟨hh, fun v hv => by simpa [qf] using h v hv⟩
  · intro h v hv; simpa [qf] using h.2 hv

lemma posSemidef_iff_qf : S.B.PosSemidef ↔ ∀ v, 0 ≤ qf S.B v := by
  have hh := isHermitian_of_transpose_eq S.B_symm
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h v; simpa [qf] using h.2 v
  · intro h; exact ⟨hh, fun v => by simpa [qf] using h v⟩

lemma det_ne_zero_of_spherical (h : FormSpherical S.B) : S.B.det ≠ 0 :=
  (formSpherical_iff.mp h).det_pos.ne'

lemma det_eq_zero_of_affine (h : FormAffine S.B) : S.B.det = 0 := by
  obtain ⟨hpsd, v, hv, hv0⟩ := h
  have h1 := (posSemidef_iff_qf.mpr hpsd).dotProduct_mulVec_zero_iff (x := v)
  exact exists_mulVec_eq_zero_iff.mp ⟨v, hv, h1.mp (by simpa [qf] using hv0)⟩

/-- Theorem 3.27 for the product of the generators in the order `s_1 s_2 ⋯ s_n`. -/
theorem theorem_3_27_principalElement (hdiag : ∀ i, S.B i i = 2)
    (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) :
    (FormSpherical S.B ↔ (∀ lam, HasEigenC S.principalElement lam → ‖lam‖ = 1) ∧
      ¬ HasEigenC S.principalElement 1) ∧
    (FormAffine S.B ↔ (∀ lam, HasEigenC S.principalElement lam → ‖lam‖ = 1) ∧
      HasEigenC S.principalElement 1) ∧
    (FormIndefinite S.B ↔ ∃ lam : ℝ, 1 < lam ∧ HasEigenC S.principalElement lam) := by
  have hone : HasEigenC S.principalElement 1 ↔ S.B.det = 0 := by
    have := hasEigenC_real_iff (S := S) 1
    rwa [pencil_one, Complex.ofReal_one] at this
  have hs : FormSpherical S.B → S.B.PosSemidef := fun h => (formSpherical_iff.mp h).posSemidef
  have ha : FormAffine S.B → S.B.PosSemidef := fun h => posSemidef_iff_qf.mpr h.1
  have hi : FormIndefinite S.B → ¬ S.B.PosSemidef := by
    rintro ⟨-, v, hv⟩ h
    exact absurd (posSemidef_iff_qf.mp h v) (not_le.mpr hv)
  have hbig : ¬ S.B.PosSemidef → ∃ lam : ℝ, 1 < lam ∧ HasEigenC S.principalElement lam := by
    intro h
    obtain ⟨x₀, h1, -, h0⟩ := exists_threshold hdiag hoff h
    exact ⟨x₀, h1, (hasEigenC_real_iff x₀).mpr h0⟩
  have hcontra : ∀ lam : ℝ, 1 < lam → HasEigenC S.principalElement lam →
      ¬ ∀ mu, HasEigenC S.principalElement mu → ‖mu‖ = 1 := by
    intro lam h1 h2 h3
    have := h3 _ h2
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith
  have hpsd_of : (∀ mu, HasEigenC S.principalElement mu → ‖mu‖ = 1) → S.B.PosSemidef := by
    intro h
    by_contra hn
    obtain ⟨x, h1, h2⟩ := hbig hn
    exact hcontra x h1 h2 h
  refine ⟨⟨fun h => ⟨fun _ => norm_eq_one_of_posSemidef (hs h),
      fun h1 => det_ne_zero_of_spherical h (hone.mp h1)⟩, fun ⟨h1, h2⟩ => ?_⟩,
    ⟨fun h => ⟨fun _ => norm_eq_one_of_posSemidef (ha h), hone.mpr (det_eq_zero_of_affine h)⟩,
      fun ⟨h1, h2⟩ => ?_⟩, ⟨fun h => hbig (hi h), fun ⟨x, h1, h2⟩ => ?_⟩⟩
  · have hp := hpsd_of h1
    intro v hv
    refine lt_of_le_of_ne (posSemidef_iff_qf.mp hp v) fun h0 => h2 (hone.mpr ?_)
    exact det_eq_zero_of_affine ⟨posSemidef_iff_qf.mp hp, v, hv, h0.symm⟩
  · have hp := hpsd_of h1
    obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.mpr (hone.mp h2)
    exact ⟨posSemidef_iff_qf.mp hp, v, hv, by simp [qf, h0]⟩
  · have hn : ¬ S.B.PosSemidef := fun hp =>
      hcontra x h1 h2 fun _ => norm_eq_one_of_posSemidef hp
    rw [posSemidef_iff_qf] at hn
    push Not at hn
    obtain ⟨v, hv⟩ := hn
    have hne : Nonempty (Fin n) := by
      by_contra he
      rw [not_nonempty_iff] at he
      simp [qf, dotProduct] at hv
    obtain ⟨i⟩ := hne
    exact ⟨⟨Pi.single i 1, by rw [qf_diag_two hdiag]; norm_num⟩, v, hv⟩

/-! ### Every order of the generators -/

private lemma wordProd_cons (S : ReflectionSystem n) (a : Fin n) (t : List (Fin n)) :
    wordProd S (a :: t) = reflectionMatrix S.B a * wordProd S t := by
  simp [wordProd]

/-- Listing the nodes in the order `σ` turns `s_{σ(1)} ⋯ s_{σ(n)}` into `s_1 ⋯ s_n`. -/
theorem principalElement_restrict_perm (S : ReflectionSystem n) (σ : Equiv.Perm (Fin n)) :
    (S.restrict σ).principalElement = (principalElementOfPerm S σ).submatrix σ σ := by
  have key : ∀ w : List (Fin n), wordProd (S.restrict σ) w =
      (wordProd S (w.map σ)).submatrix σ σ := by
    intro w
    induction w with
    | nil => simp [wordProd]
    | cons a t ih =>
      rw [wordProd_cons, List.map_cons, wordProd_cons, ih,
        ← submatrix_mul_equiv _ _ σ σ σ]
      congr 1
      ext i j
      simp [reflectionMatrix, restrict]
  rw [principalElement_eq_ofPerm_one, principalElementOfPerm, principalElementOfPerm, key]
  simp

lemma hasEigenC_submatrix_perm (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) (lam : ℂ) :
    HasEigenC (M.submatrix σ σ) lam ↔ HasEigenC M lam := by
  have key : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)),
      HasEigenC M lam → HasEigenC (M.submatrix σ σ) lam := by
    rintro M σ ⟨v, hv, h⟩
    refine ⟨v ∘ σ, fun h0 => hv ?_, ?_⟩
    · ext i
      simpa using congrFun h0 (σ.symm i)
    · ext i
      have := congrFun h (σ i)
      simp only [mulVec, dotProduct, map_apply, submatrix_apply, Function.comp, Pi.smul_apply]
        at this ⊢
      rw [← this]
      exact Equiv.sum_comp σ (fun j => (M (σ i) j : ℂ) * v j)
  refine ⟨fun h => ?_, key M σ⟩
  have := key _ σ.symm h
  simpa using this

lemma qf_submatrix_perm (B : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    qf (B.submatrix σ σ) (v ∘ σ) = qf B v := by
  simp only [qf, dotProduct, mulVec, submatrix_apply, Function.comp]
  rw [← Equiv.sum_comp σ (fun i => v i * ∑ j, B i j * v j)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Equiv.sum_comp σ (fun j => B (σ i) j * v j)]

/-- **Theorem 3.27, for every Coxeter element**: let `Γ` be a classical Coxeter graph, bipartite
or not, and let `w` be the product of the generators in any order.
* `Γ` is spherical iff all eigenvalues of `w` have modulus `1` and `1` is not an eigenvalue.
* `Γ` is affine iff all eigenvalues of `w` have modulus `1` and `1` is an eigenvalue.
* `Γ` is indefinite iff `w` has a real eigenvalue greater than `1`. -/
theorem theorem_3_27_general (Γ : MixedSignCoxeterGraph n) (hΓ : Γ.IsClassical)
    {w : List (Fin n)} (hw : IsPrincipalWord w) :
    (FormSpherical Γ.toBilinearForm ↔
      (∀ lam, HasEigenC (Γ.toReflectionSystem.wordProd w) lam → ‖lam‖ = 1) ∧
        ¬ HasEigenC (Γ.toReflectionSystem.wordProd w) 1) ∧
    (FormAffine Γ.toBilinearForm ↔
      (∀ lam, HasEigenC (Γ.toReflectionSystem.wordProd w) lam → ‖lam‖ = 1) ∧
        HasEigenC (Γ.toReflectionSystem.wordProd w) 1) ∧
    (FormIndefinite Γ.toBilinearForm ↔
      ∃ lam : ℝ, 1 < lam ∧ HasEigenC (Γ.toReflectionSystem.wordProd w) lam) := by
  obtain ⟨σ, rfl⟩ := (definition_2_53_isPrincipalWord_iff w).mp hw
  set S := Γ.toReflectionSystem with hS
  have hC := RootPositivity.isCoxeterForm_of_isClassical hΓ
  have hoff : ∀ i j, i ≠ j → S.B i j ≤ 0 := by
    intro i j hij
    rcases hC.2 i j hij with ⟨m, hm, h⟩ | h
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have : 0 ≤ Real.cos (Real.pi / m) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by have := Real.pi_pos; have : 0 ≤ Real.pi / m := by positivity
            linarith)
        (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm')
      rw [h]; linarith
    · linarith
  have key := theorem_3_27_principalElement (S := S.restrict σ) (fun i => hC.1 (σ i))
    (fun i j hij => hoff _ _ (σ.injective.ne hij))
  have hqf : ∀ v, qf (S.restrict σ).B (v ∘ σ) = qf S.B v := qf_submatrix_perm S.B σ
  have hqf' : ∀ v, qf (S.restrict σ).B v = qf S.B (v ∘ σ.symm) := fun v => by
    rw [← hqf]; congr 1; ext i; simp
  have hne : ∀ (τ : Equiv.Perm (Fin n)) (v : Fin n → ℝ), v ≠ 0 → v ∘ τ ≠ 0 := by
    intro τ v hv h0
    exact hv (by ext i; simpa using congrFun h0 (τ.symm i))
  have h1 : FormSpherical (S.restrict σ).B ↔ FormSpherical S.B :=
    ⟨fun h v hv => by rw [← hqf]; exact h _ (hne _ _ hv),
      fun h v hv => by rw [hqf']; exact h _ (hne _ _ hv)⟩
  have h2 : FormAffine (S.restrict σ).B ↔ FormAffine S.B :=
    ⟨fun ⟨h, v, hv, h0⟩ => ⟨fun v => by rw [← hqf]; exact h _,
        _, hne σ.symm v hv, by rw [← hqf']; exact h0⟩,
      fun ⟨h, v, hv, h0⟩ => ⟨fun v => by rw [hqf']; exact h _,
        _, hne σ v hv, by rw [hqf]; exact h0⟩⟩
  have h3 : FormIndefinite (S.restrict σ).B ↔ FormIndefinite S.B :=
    ⟨fun ⟨⟨u, hu⟩, v, hv⟩ => ⟨⟨_, by rw [← hqf']; exact hu⟩, _, by rw [← hqf']; exact hv⟩,
      fun ⟨⟨u, hu⟩, v, hv⟩ => ⟨⟨_, by rw [hqf]; exact hu⟩, _, by rw [hqf]; exact hv⟩⟩
  rw [principalElement_restrict_perm, h1, h2, h3] at key
  simp only [hasEigenC_submatrix_perm] at key
  exact key

/-! ### Theorem 3.28 -/

/-- **Theorem 3.28, corrected, for every classical graph**: let `Γ'` be an induced subgraph of
`Γ` whose nodes are multiplied in the same order as in `Γ`. A real eigenvalue `λ' > 1` of
`w(Γ')` is at most some real eigenvalue of `w(Γ)`. -/
theorem theorem_3_28_general {m : ℕ} (hdiag : ∀ i, S.B i i = 2)
    (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) {f : Fin m → Fin n} (hf : StrictMono f) {lam' : ℝ}
    (h1 : 1 < lam') (h' : HasEigenC (S.restrict f).principalElement lam') :
    ∃ lam : ℝ, lam' ≤ lam ∧ HasEigenC S.principalElement lam := by
  have hsub : ∀ x, pencil (S.restrict f) x = (pencil S x).submatrix f f := by
    intro x
    ext i j
    simp [pencil, howlettU_apply, restrict, hf.lt_iff_lt, hf.injective.eq_iff]
  have hsing := (hasEigenC_real_iff (S := S.restrict f) lam').mp h'
  have hn : ¬ S.B.PosSemidef := by
    intro hp
    have hp' : (S.restrict f).B.PosSemidef := hp.submatrix f
    have := norm_eq_one_of_posSemidef hp' h'
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith
  obtain ⟨x₀, hx₀, habove, h0⟩ := exists_threshold hdiag hoff hn
  refine ⟨x₀, ?_, (hasEigenC_real_iff x₀).mpr h0⟩
  by_contra hlt
  push Not at hlt
  have hoffx := pencil_off_nonpos hoff (by linarith : (0 : ℝ) ≤ lam')
  have hP := (habove lam' hlt).submatrix hoffx hf.injective
  refine hP.det_ne_zero (fun i j hij => hoffx _ _ (hf.injective.ne hij)) ?_
  rw [← hsub]
  exact hsing

/-! #### The two Coxeter elements of Theorem 3.28 need compatible orders -/

/-- A 4-cycle `0 - 1 - 2 - 3 - 0` with all labels `∞`, and a node `4` joined to node `0` with
label `3`. All nodes are positive. -/
def cycleTailGraph : MixedSignCoxeterGraph 5 where
  sign _ := Sign.pos
  weight i j :=
    if (i.val < 4 ∧ j.val < 4) ∧ ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val) then none
    else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then some 3 else some 2
  weight_symm i j := by revert i j; decide
  weight_ge_two i j k h := by split_ifs at h <;> cases h <;> omega

private def genTail (i : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ :=
  1 - of fun r c => if r = i then
    !![2, -2, 0, -2, -1; -2, 2, -2, 0, 0; 0, -2, 2, -2, 0; -2, 0, -2, 2, 0; -1, 0, 0, 0, 2] i c
    else 0

private def genCycle (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  1 - of fun r c => if r = i then !![2, -2, 0, -2; -2, 2, -2, 0; 0, -2, 2, -2; -2, 0, -2, 2] i c
    else 0

private lemma cycleTailGraph_form : cycleTailGraph.toBilinearForm =
    !![2, -2, 0, -2, -1; -2, 2, -2, 0, 0; 0, -2, 2, -2, 0; -2, 0, -2, 2, 0; -1, 0, 0, 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycleTailGraph, MixedSignCoxeterGraph.toBilinearForm, edgeEntry, Sign.toReal,
      Real.cos_pi_div_three]

private lemma wordProd_tail (w : List (Fin 5)) :
    cycleTailGraph.toReflectionSystem.wordProd w =
      (w.map genTail).prod.map (Int.cast : ℤ → ℝ) := by
  refine wordProd_eq_map_intCast _ genTail (fun i => ?_) w
  ext r c
  rw [reflectionMatrix_apply, cycleTailGraph_form]
  fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [genTail, one_apply] <;> norm_num

private lemma wordProd_cycle (w : List (Fin 4)) :
    (cycleTailGraph.toReflectionSystem.deleteNode 4).wordProd w =
      (w.map genCycle).prod.map (Int.cast : ℤ → ℝ) := by
  have hgen : ∀ i, reflectionMatrix (cycleTailGraph.toReflectionSystem.deleteNode 4).B i =
      (genCycle i).map (Int.cast : ℤ → ℝ) := by
    intro i
    have hB : (cycleTailGraph.toReflectionSystem.deleteNode 4).B =
        !![2, -2, 0, -2; -2, 2, -2, 0; 0, -2, 2, -2; -2, 0, -2, 2] := by
      change cycleTailGraph.toBilinearForm.submatrix (Fin.succAbove 4) (Fin.succAbove 4) = _
      rw [cycleTailGraph_form]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    ext r c
    rw [reflectionMatrix_apply, hB]
    fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [genCycle, one_apply] <;> norm_num
  induction w with
  | nil => ext r c; simp [wordProd, one_apply]
  | cons a t ih =>
    rw [wordProd_cons, ih, hgen, List.map_cons, List.prod_cons]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm

private lemma tail_annihilated :
    ([0, 2, 1, 3, 4].map genTail).prod ^ 5 - 12 • ([0, 2, 1, 3, 4].map genTail).prod ^ 4 -
      33 • ([0, 2, 1, 3, 4].map genTail).prod ^ 3 - 33 • ([0, 2, 1, 3, 4].map genTail).prod ^ 2 -
      12 • ([0, 2, 1, 3, 4].map genTail).prod + 1 = 0 := by
  decide +kernel

private lemma tail_eigen_norm_lt {μ : ℂ}
    (h : HasEigenC (cycleTailGraph.toReflectionSystem.wordProd [0, 2, 1, 3, 4]) μ) :
    ‖μ‖ < 15 := by
  have hp : μ ^ 5 = 12 * μ ^ 4 + 33 * μ ^ 3 + 33 * μ ^ 2 + 12 * μ - 1 := by
    obtain ⟨v, hv, heig⟩ := h
    rw [wordProd_tail, map_intCast_map_ofReal] at heig
    obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
    have hann := congrArg (Int.castRingHom ℂ).mapMatrix tail_annihilated
    simp only [map_add, map_sub, map_pow, map_nsmul, map_one, map_zero, RingHom.mapMatrix_apply,
      Int.coe_castRingHom] at hann
    have key := congrArg (fun A => (A *ᵥ v) i) hann
    simp only [add_mulVec, sub_mulVec, smul_mulVec, pow_mulVec_of_mulVec_eq_smul heig,
      one_mulVec, zero_mulVec, heig] at key
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      nsmul_eq_mul] at key
    have : (μ ^ 5 - (12 * μ ^ 4 + 33 * μ ^ 3 + 33 * μ ^ 2 + 12 * μ - 1)) * v i = 0 := by
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat,
        Pi.ofNat_apply] at key
      linear_combination key
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hi)
  by_contra hge
  push Not at hge
  set r := ‖μ‖ with hr
  have hle : r ^ 5 ≤ 12 * r ^ 4 + 33 * r ^ 3 + 33 * r ^ 2 + 12 * r + 1 := by
    calc r ^ 5 = ‖μ ^ 5‖ := (norm_pow _ _).symm
      _ = ‖12 * μ ^ 4 + 33 * μ ^ 3 + 33 * μ ^ 2 + 12 * μ - 1‖ := by rw [hp]
      _ ≤ ‖12 * μ ^ 4‖ + ‖33 * μ ^ 3‖ + ‖33 * μ ^ 2‖ + ‖12 * μ‖ + ‖(1 : ℂ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add₄_le)
      _ = _ := by simp [hr]
  nlinarith [pow_pos (by linarith : 0 < r) 2, pow_pos (by linarith : 0 < r) 3,
    pow_pos (by linarith : 0 < r) 4, mul_nonneg (sub_nonneg.mpr hge) (pow_pos (by linarith :
      0 < r) 4).le, mul_nonneg (sub_nonneg.mpr hge) (pow_pos (by linarith : 0 < r) 3).le,
    mul_nonneg (sub_nonneg.mpr hge) (pow_pos (by linarith : 0 < r) 2).le,
    mul_nonneg (sub_nonneg.mpr hge) (by linarith : 0 ≤ r)]

private lemma cycle_real_eigenvalue : ∃ lam : ℝ, 27 ≤ lam ∧
    HasEigenC ((cycleTailGraph.toReflectionSystem.deleteNode 4).wordProd [0, 1, 2, 3]) lam := by
  have hW : ([0, 1, 2, 3].map genCycle).prod =
      !![23, 6, 16, -10; 10, 3, 6, -4; 4, 2, 3, -2; 2, 0, 2, -1] := by decide +kernel
  have hdet : ∀ x : ℝ, (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
      !![23, 6, 16, -10; 10, 3, 6, -4; 4, 2, 3, -2; 2, 0, 2, -1]).det =
        x ^ 4 - 28 * x ^ 3 + 6 * x ^ 2 - 28 * x + 1 := by
    intro x
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, one_apply]
    ring
  obtain ⟨x, ⟨hx1, -⟩, hx⟩ : ∃ x ∈ Set.Icc (27 : ℝ) 28,
      x ^ 4 - 28 * x ^ 3 + 6 * x ^ 2 - 28 * x + 1 = 0 :=
    intermediate_value_Icc (f := fun x : ℝ => x ^ 4 - 28 * x ^ 3 + 6 * x ^ 2 - 28 * x + 1)
      (by norm_num) (by fun_prop) ⟨by norm_num, by norm_num⟩
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.mpr ((hdet x).trans hx)
  refine ⟨x, hx1, fun i => (v i : ℂ), fun h => hv ?_, ?_⟩
  · ext i; simpa using congrFun h i
  · rw [wordProd_cycle, hW]
    ext i
    have h1 := congrFun h0 i
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h1
    have h2 := congrArg (fun t : ℝ => (t : ℂ)) h1
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    push_cast at h2
    rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    fin_cases i <;> fin_cases j <;> simp

/-- **Theorem 3.28, erratum**: when `Γ/(r_i)` contains a cycle, its Coxeter elements have
different spectral radii, and the printed theorem allows any choice. Here `Γ` is
`cycleTailGraph`, and a Coxeter element of `Γ/(r_5)` has a larger spectral radius than a Coxeter
element of `Γ`. So `λ(w₁) ≥ λ(w₂)` needs `w₂` to use the order of `w₁`. -/
theorem theorem_3_28_order_counterexample :
    cycleTailGraph.IsClassical ∧ IsPrincipalWord [(0 : Fin 5), 2, 1, 3, 4] ∧
      IsPrincipalWord [(0 : Fin 4), 1, 2, 3] ∧
      spectralRadius (cycleTailGraph.toReflectionSystem.wordProd [0, 2, 1, 3, 4]) <
        spectralRadius ((cycleTailGraph.toReflectionSystem.deleteNode 4).wordProd [0, 1, 2, 3]) := by
  refine ⟨fun _ => rfl, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  have h1 := spectralRadius_le_of_forall
    (cycleTailGraph.toReflectionSystem.wordProd [0, 2, 1, 3, 4]) (C := 15) (by norm_num)
    fun _ h => (tail_eigen_norm_lt h).le
  obtain ⟨x, hx, h⟩ := cycle_real_eigenvalue
  have h2 := norm_le_spectralRadius _ h
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
  linarith

end MixedSignCoxeter
