/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HironakaCoxeter.Model

@[expose] public section

/-!
# Lemma 2.7, following the paper's proof (arXiv:1110.1013, pp. 10-11)

`lemma_2_7` in `Section2.lean` gets the lemma from a more general product formula. This file proves
it again in the paper's own way, to be read beside the paper: multiply `U` by `f_1`, `f_2`, ... and
watch one row change at each step. `website/hironaka-lemma-2-7.qmd` explains it line by line.
-/

open Matrix

namespace HironakaCoxeter.SignedGraph

variable {n : ℕ} (Γ : SignedGraph n) (K : Type*) [Field K]

/-- `U f_1 ⋯ f_k`: the first `k` rows are those of `-c Uᵀ`, the others are still those of `U`. -/
noncomputable def stage (c : K) (k : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun i j => if (i : ℕ) < k then -(c * Γ.U K j i) else Γ.U K i j

/-- Column `k` of the matrix before step `k` has one nonzero entry, the sign on the diagonal. -/
lemma stage_column (c : K) (k i : Fin n) :
    Γ.stage K c k i k = if i = k then Γ.s K k else 0 := by
  rcases lt_trichotomy i k with h | rfl | h
  · simp [stage, h, h.ne, Γ.U_lower K h]
  · simp [stage, Γ.U_diag K]
  · simp [stage, h.not_gt, h.ne', Γ.U_lower K h]

/-- Multiplying by `f_k` changes row `k` only. -/
lemma stage_mul_fMap (c : K) (k : Fin n) :
    Γ.stage K c k * Γ.fMap K c k = Γ.stage K c (k + 1) := by
  ext i j
  have h : (Γ.stage K c k * Γ.fMap K c k) i j =
      Γ.stage K c k i j - Γ.stage K c k i k * (Γ.s K k * Γ.B K c k j) := by
    simp [Matrix.mul_apply, fMap, mul_sub, Finset.sum_sub_distrib]
  rw [h, stage_column]
  rcases lt_trichotomy i k with hi | rfl | hi
  · simp [stage, hi, hi.ne, hi.le]
  · simp [stage, B, ← mul_assoc, Γ.s_mul_self K]
  · simp [stage, hi.not_gt, hi.ne', hi.not_ge]

/-- **Lemma 2.7** without the inverse: `U f_1 ⋯ f_n = -c Uᵀ`. -/
theorem U_mul_prod_fMap (c : K) :
    Γ.U K * (List.ofFn (Γ.fMap K c)).prod = -(c • (Γ.U K)ᵀ) := by
  have key : ∀ k ≤ n, Γ.U K * ((List.ofFn (Γ.fMap K c)).take k).prod = Γ.stage K c k := by
    intro k
    induction k with
    | zero => intro _; ext i j; simp [stage]
    | succ k ih =>
      intro hk
      rw [List.prod_take_succ _ _ (by simpa using hk), ← Matrix.mul_assoc, ih (by omega)]
      simpa using Γ.stage_mul_fMap K c ⟨k, hk⟩
  have h := key n le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  ext i j
  simp [stage]

/-- **Lemma 2.7**: `f_1 ⋯ f_n = -c U⁻¹ Uᵀ`. -/
theorem lemma_2_7_direct (c : K) :
    (List.ofFn (Γ.fMap K c)).prod = -(c • ((Γ.U K)⁻¹ * (Γ.U K)ᵀ)) := by
  have hU : IsUnit (Γ.U K).det := by
    have ht : (Γ.U K).IsUpperTriangular := fun i j h => Γ.U_lower K h
    rw [Matrix.det_of_isUpperTriangular ht]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => by
      rw [Γ.U_diag K]; exact Γ.s_ne_zero K i).isUnit
  have h := congrArg ((Γ.U K)⁻¹ * ·) (Γ.U_mul_prod_fMap K c)
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU] using h

end HironakaCoxeter.SignedGraph
