/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixedSignCoxeter.SpectralClassification
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# Inertia of real symmetric matrices and Haynsworth additivity

The inertia of a real symmetric matrix `A` is the triple `(p, q, l)` counting positive, negative
and zero eigenvalues. Mathlib has the coordinate-free version for quadratic forms
(`QuadraticForm.sigPos`, `sigNeg`, and Sylvester's law); this file moves it to matrices, ties it
to eigenvalue counts, and proves the two facts that graph growth needs.

## Main definitions
* `MixedSignCoxeter.inertia A`: `(sigPos, sigNeg, finrank radical)` of `x ↦ xᵀ A x`.

## Main results
* `inertia_eq_eigenvalues`: for symmetric `A`, these are the numbers of positive, negative and
  zero eigenvalues. `ReflectionSystem.signature_eq_inertia`: `signature S = inertia S.B`.
* `inertia_congr`: `Pᵀ A P` and `A` have the same inertia, for invertible `P`.
* `inertia_fromBlocks_zero`: the inertia of a block-diagonal matrix is the sum.
* `haynsworth`, `haynsworth₂₂`: **Haynsworth inertia additivity**. For symmetric `A`, `D` and
  `A` invertible, `In [[A, B], [Bᵀ, D]] = In A + In (D - Bᵀ A⁻¹ B)`; the same with the
  roles of the blocks exchanged when `D` is invertible.
* `sigPos_le_add_of_le_on`: if `Q' ≤ Q` on a subspace of codimension at most `k`, then
  `sigPos Q' ≤ sigPos Q + k`. This is the interlacing bound, with no invertibility.
-/

open Matrix QuadraticForm QuadraticMap

namespace MixedSignCoxeter

section Forms

variable {M M' : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup M'] [Module ℝ M'] [FiniteDimensional ℝ M']

/-- If `Q' ≤ Q` on a subspace `H` of codimension at most `k`, then `sigPos Q' ≤ sigPos Q + k`. -/
theorem sigPos_le_add_of_le_on {Q Q' : QuadraticForm ℝ M} (H : Submodule ℝ M) {k : ℕ}
    (hH : Module.finrank ℝ M ≤ Module.finrank ℝ H + k) (h : ∀ x ∈ H, Q' x ≤ Q x) :
    sigPos Q' ≤ sigPos Q + k := by
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q'
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V H
  have h2 := Submodule.finrank_le (V ⊔ H)
  have h3 : Module.finrank ℝ (V ⊓ H : Submodule ℝ M) ≤ sigPos Q := by
    refine le_sigPos_of_posDef Q fun x hx => ?_
    have hx' : (⟨x.1, x.2.1⟩ : V) ≠ 0 := fun h0 =>
      hx (Subtype.ext (by simpa using congrArg Subtype.val h0))
    have := hpos _ hx'
    simp only [restrict_apply] at this ⊢
    exact this.trans_le (h x.1 x.2.2)
  omega

/-- The negative counterpart of `sigPos_le_add_of_le_on`. -/
theorem sigNeg_le_add_of_le_on {Q Q' : QuadraticForm ℝ M} (H : Submodule ℝ M) {k : ℕ}
    (hH : Module.finrank ℝ M ≤ Module.finrank ℝ H + k) (h : ∀ x ∈ H, Q x ≤ Q' x) :
    sigNeg Q' ≤ sigNeg Q + k := by
  rw [← sigPos_neg, ← sigPos_neg]
  exact sigPos_le_add_of_le_on H hH fun x hx => by simpa using h x hx

/-- Restricting a form along an injective linear map does not increase `sigPos`, and it lowers
it by at most the codimension. -/
theorem sigPos_comp_bounds (Q : QuadraticForm ℝ M') (f : M →ₗ[ℝ] M')
    (hf : Function.Injective f) :
    sigPos (Q.comp f) ≤ sigPos Q ∧
      sigPos Q + Module.finrank ℝ M ≤ sigPos (Q.comp f) + Module.finrank ℝ M' := by
  constructor
  · obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
    rw [← hV, (Submodule.equivMapOfInjective f hf V).finrank_eq]
    refine le_sigPos_of_posDef Q ?_
    rintro ⟨_, x, hx, rfl⟩ hne
    have := hpos ⟨x, hx⟩ (fun h0 => hne (by
      have : x = 0 := congrArg Subtype.val h0
      simp [this]))
    simpa using this
  · obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.range f)
    have h2 := Submodule.finrank_le (V ⊔ LinearMap.range f)
    have h3 := LinearMap.finrank_range_of_inj hf
    have h4 : Module.finrank ℝ (V.comap f) =
        Module.finrank ℝ (V ⊓ LinearMap.range f : Submodule ℝ M') := by
      rw [(Submodule.equivMapOfInjective f hf _).finrank_eq, Submodule.map_comap_eq, inf_comm]
    have h5 : Module.finrank ℝ (V.comap f) ≤ sigPos (Q.comp f) := by
      refine le_sigPos_of_posDef _ fun x hx => ?_
      have hx' : (⟨f x.1, x.2⟩ : V) ≠ 0 := fun h0 => hx (Subtype.ext (hf (by
        simpa using congrArg Subtype.val h0)))
      simpa using hpos _ hx'
    omega

end Forms

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The inertia `(p, q, l)` of the quadratic form `x ↦ xᵀ A x`: the largest dimensions of a
positive and of a negative definite subspace, and the dimension of the radical. For symmetric
`A` these are the eigenvalue counts (`inertia_eq_eigenvalues`). -/
noncomputable def inertia (A : Matrix n n ℝ) : ℕ × ℕ × ℕ :=
  (sigPos A.toQuadraticForm', sigNeg A.toQuadraticForm',
    Module.finrank ℝ A.toQuadraticForm'.radical)

/-- The three counts add up to the size of the matrix. -/
theorem inertia_sum (A : Matrix n n ℝ) :
    (inertia A).1 + (inertia A).2.1 + (inertia A).2.2 = Fintype.card n := by
  simpa [inertia] using sigPos_add_sigNeg_add_radical (Q := A.toQuadraticForm')

/-- The first two counts determine the inertia. -/
lemma inertia_ext_of_card {A : Matrix n n ℝ} {p q l : ℕ} (hp : (inertia A).1 = p)
    (hq : (inertia A).2.1 = q) (hl : p + q + l = Fintype.card n) : inertia A = (p, q, l) := by
  have := inertia_sum A
  refine Prod.ext hp (Prod.ext hq ?_)
  simp only
  omega

lemma toQuadraticForm'_apply_dotProduct (A : Matrix n n ℝ) (x : n → ℝ) :
    A.toQuadraticForm' x = x ⬝ᵥ (A *ᵥ x) := by
  simp [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

lemma inertia_of_equivalent {A : Matrix n n ℝ} {B : Matrix m m ℝ}
    (h : Equivalent A.toQuadraticForm' B.toQuadraticForm') : inertia A = inertia B := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  simp only [inertia, h.sigPos_eq, h.sigNeg_eq, h.rank_radical_eq]

/-- **Sylvester's law of inertia** for matrices: congruent matrices have the same inertia. The
index types may differ, so this also covers relabelling the nodes. -/
theorem inertia_congr (A : Matrix n n ℝ) (P : Matrix n n ℝ) (hP : IsUnit P.det) :
    inertia (Pᵀ * A * P) = inertia A := by
  refine inertia_of_equivalent ⟨⟨Matrix.toLinearEquiv' P
    (P.invertibleOfIsUnitDet hP), fun x => ?_⟩⟩
  change A.toQuadraticForm' (P *ᵥ x) = _
  rw [toQuadraticForm'_apply_dotProduct, toQuadraticForm'_apply_dotProduct, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose]

/-- Relabelling the nodes does not change the inertia. -/
theorem inertia_submatrix (A : Matrix n n ℝ) (e : m ≃ n) :
    inertia (A.submatrix e e) = inertia A := by
  refine inertia_of_equivalent ⟨⟨LinearEquiv.funCongrLeft ℝ ℝ e.symm, fun x => ?_⟩⟩
  change A.toQuadraticForm' (x ∘ e.symm) = _
  rw [toQuadraticForm'_apply_dotProduct, toQuadraticForm'_apply_dotProduct, submatrix_mulVec_equiv]
  simp only [dotProduct]
  exact Fintype.sum_equiv e.symm _ _ fun i => by simp

/-- The inertia of a diagonal matrix counts the signs of its entries. -/
theorem inertia_diagonal (w : n → ℝ) :
    inertia (Matrix.diagonal w) = ((Finset.univ.filter fun i => 0 < w i).card,
      (Finset.univ.filter fun i => w i < 0).card, (Finset.univ.filter fun i => w i = 0).card) := by
  have hQ : (Matrix.diagonal w).toQuadraticForm' = weightedSumSquares ℝ w := by
    ext x
    rw [toQuadraticForm'_apply_dotProduct, weightedSumSquares_apply]
    simp only [dotProduct, mulVec_diagonal, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : (Finset.univ.filter fun i => 0 < w i).card + (Finset.univ.filter fun i => w i < 0).card
      + (Finset.univ.filter fun i => w i = 0).card = Fintype.card n := by
    rw [← Finset.card_univ, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (w i) 0 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  refine inertia_ext_of_card ?_ ?_ h3
  · simp only [inertia, hQ, sigPos_weightedSumSquares, Set.ncard_eq_toFinset_card']
    congr 1; ext; simp
  · simp only [inertia, hQ, sigNeg_weightedSumSquares, Set.ncard_eq_toFinset_card']
    congr 1; ext; simp

/-- The spectral theorem in the form used here: `A = (Uᵀ)ᵀ diag(λ) Uᵀ` with `Uᵀ` orthogonal; the
coordinates `Uᵀ x` are the overlaps with the orthonormal eigenvectors. -/
lemma exists_congr_diagonal {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ P : Matrix n n ℝ, IsUnit P.det ∧ P * Pᵀ = 1 ∧ Pᵀ * P = 1 ∧
      A = Pᵀ * Matrix.diagonal hA.eigenvalues * P ∧
      ∀ x j, (P *ᵥ x) j = ∑ i, hA.eigenvectorBasis j i * x i := by
  set U : Matrix n n ℝ := hA.eigenvectorUnitary.1
  have hs : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h1 : U * Uᵀ = 1 := hs ▸ Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h2 : Uᵀ * U = 1 := hs ▸ Unitary.coe_star_mul_self hA.eigenvectorUnitary
  refine ⟨Uᵀ, ?_, by rwa [transpose_transpose], by rwa [transpose_transpose], ?_,
    fun x j => rfl⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ h2)
  · rw [transpose_transpose, ← hs]
    exact hA.spectral_theorem

/-- For a symmetric matrix the inertia counts eigenvalues with multiplicity. -/
theorem inertia_eq_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    inertia A = ((Finset.univ.filter fun i => 0 < hA.eigenvalues i).card,
      (Finset.univ.filter fun i => hA.eigenvalues i < 0).card,
      (Finset.univ.filter fun i => hA.eigenvalues i = 0).card) := by
  obtain ⟨P, hP, -, -, h, -⟩ := exists_congr_diagonal hA
  conv_lhs => rw [h]
  rw [inertia_congr _ _ hP, inertia_diagonal]

/-- Shifting by `t`: the inertia of `A - t I` counts the eigenvalues above, below and at `t`. -/
theorem inertia_sub_smul_one {A : Matrix n n ℝ} (hA : A.IsHermitian) (t : ℝ) :
    inertia (A - t • (1 : Matrix n n ℝ)) =
      ((Finset.univ.filter fun i => t < hA.eigenvalues i).card,
      (Finset.univ.filter fun i => hA.eigenvalues i < t).card,
      (Finset.univ.filter fun i => hA.eigenvalues i = t).card) := by
  obtain ⟨P, hP, -, h1, h, -⟩ := exists_congr_diagonal hA
  have : A - t • (1 : Matrix n n ℝ) =
      Pᵀ * Matrix.diagonal (fun i => hA.eigenvalues i - t) * P := by
    have hd : Matrix.diagonal (fun i => hA.eigenvalues i - t) =
        Matrix.diagonal hA.eigenvalues - t • (1 : Matrix n n ℝ) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, ← h, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, h1]
  rw [this, inertia_congr _ _ hP, inertia_diagonal]
  simp only [sub_pos, sub_neg, sub_eq_zero]

/-- The inertia of a block-diagonal symmetric matrix is the sum of the inertias. -/
theorem inertia_fromBlocks_zero {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.IsHermitian)
    (hD : D.IsHermitian) : inertia (fromBlocks A 0 0 D) = inertia A + inertia D := by
  obtain ⟨P, hP, -, -, h, -⟩ := exists_congr_diagonal hA
  obtain ⟨R, hR, -, -, h', -⟩ := exists_congr_diagonal hD
  have hb : fromBlocks A 0 0 D = (fromBlocks P 0 0 R)ᵀ *
      Matrix.diagonal (Sum.elim hA.eigenvalues hD.eigenvalues) * fromBlocks P 0 0 R := by
    rw [← fromBlocks_diagonal, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp [← h, ← h']
  rw [hb, inertia_congr _ _ (by rw [det_fromBlocks_zero₂₁]; exact hP.mul hR), inertia_diagonal,
    inertia_eq_eigenvalues hA, inertia_eq_eigenvalues hD]
  simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- **Haynsworth inertia additivity.** For symmetric `A`, `D` with `A` invertible, the inertia
of `[[A, B], [Bᵀ, D]]` is that of `A` plus that of the Schur complement `D - Bᵀ A⁻¹ B`. The
Schur complement may be singular. -/
theorem haynsworth {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.IsHermitian)
    (hD : D.IsHermitian) (hdet : A.det ≠ 0) (B : Matrix m n ℝ) :
    inertia (fromBlocks A B Bᵀ D) = inertia A + inertia (D - Bᵀ * A⁻¹ * B) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hAt : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hA
  have hDt : Dᵀ = D := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hD
  have hS : (D - Bᵀ * A⁻¹ * B).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [transpose_mul, transpose_nonsing_inv, hAt, hDt, Matrix.mul_assoc]
  have hL : fromBlocks A B Bᵀ D = (fromBlocks 1 (A⁻¹ * B) 0 1)ᵀ *
      fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B) * fromBlocks 1 (A⁻¹ * B) 0 1 := by
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp [transpose_mul, transpose_nonsing_inv, hAt, Matrix.mul_assoc, nonsing_inv_mul _ hu,
      mul_nonsing_inv_cancel_left _ _ hu]
  rw [hL, inertia_congr _ _ (by simp), inertia_fromBlocks_zero hA hS]

/-- Haynsworth additivity with the pivot in the lower-right block. -/
theorem haynsworth₂₂ {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.IsHermitian)
    (hD : D.IsHermitian) (hdet : D.det ≠ 0) (B : Matrix m n ℝ) :
    inertia (fromBlocks A B Bᵀ D) = inertia D + inertia (A - B * D⁻¹ * Bᵀ) := by
  have h := haynsworth hD hA hdet Bᵀ
  rw [transpose_transpose] at h
  rw [← h, ← inertia_submatrix _ (Equiv.sumComm n m)]
  congr 1
  ext (i | i) (j | j) <;> rfl

end MixedSignCoxeter

namespace ReflectionSystem

/-- The signature of a reflection system (Definition 2.47) is the inertia of its form. -/
theorem signature_eq_inertia {n : ℕ} (S : ReflectionSystem n) :
    S.signature = MixedSignCoxeter.inertia S.B :=
  (MixedSignCoxeter.inertia_eq_eigenvalues S.B_isHermitian).symm

end ReflectionSystem
