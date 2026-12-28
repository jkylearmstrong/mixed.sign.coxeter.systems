/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixedSignCoxeter.Inertia
public import MixedSignCoxeter.SignBlocks
public import MixedSignCoxeter.PrincipalSpectra

@[expose] public section

/-!
# Growing a graph one node or one edge at a time

`B'` is the form of a graph grown from a graph with form `B` by one step. This file proves how
the determinant, the signature, the characteristic polynomial and the eigenvalues change, and
that every graph with at least one node arises from a single node by such steps. The matrix
identities come first, over any commutative ring where possible; the graph statements follow,
for cosine graphs (`CosineCoxeterGraph`), so for every label and for real cosines.

## Node addition (new node of sign `δ`, cosines `c`)
* `det_border`, `CosineCoxeterGraph.addNode_det`: `det B' = 2δ det B - 4 cᵀ adj(B) c`, for every
  `B`, singular or not. `addNode_det_eq_mul_newPivot`: `det B' = det B · s` with the Schur
  complement `s = 2δ - 4 cᵀ B⁻¹ c`, if `det B ≠ 0`.
* `inertia_border`, `addNode_signature`: if `det B ≠ 0`, the signature gains the sign of `s`
  (Haynsworth additivity). `addNode_signature_of_det`: that is the sign of `det B · det B'`.
* `addNode_eigenCount_bounds`: for every `B`, each count stays the same or goes up by one;
  `eigenvalues_border_interlace`: the same at every threshold (Cauchy interlacing).
* `charpoly_border`, `addNode_charpoly`, `addNode_det_sub_smul_one`: the characteristic
  polynomial; `addNode_charpoly_single` for a new node with a single edge.
* `eigenvalue_border_iff_secular`, `addNode_eigenvalue_iff_secular`: off the spectrum of `B`, the
  eigenvalues of `B'` are the roots of the secular equation.

## Edge addition (cosine `c` between old nodes `i ≠ j`, `t = c - c_ij`)
* `det_add_edgeUnit`, `setEdge_det`: `det B' = det B - 4t adj(B)_ij - 4t² det B_{∖{i, j}}`, for
  every `B`, singular or not. `setEdge_det_eq_mul_det`: `det B' = det B · det K` for the `2 × 2`
  matrix `K` in the entries of `B⁻¹`, if `det B ≠ 0`.
* `inertia_add_edgeUnit`, `setEdge_signature`: `sig B' + (1, 1, 0) = sig B + In L` for the
  symmetric `2 × 2` matrix `L`, if `det B ≠ 0`.
* `setEdge_eigenCount_bounds`, `eigenvalues_add_edgeUnit_interlace`: for every `B`, each count
  moves by at most one, up or down.
* `charpoly_add_edgeUnit`: the characteristic polynomial.

## Construction
* `BuiltFrom C`: built from one node by adding isolated nodes and edges with cosines in `C`.
* `builtFrom_iff`: these are exactly the loop-free graphs with at least one node and edge cosines
  in `C`. `simplyLaced_iff_builtFrom`: for `C = {1/2}` they are the `simplyLacedGraph`s.

## Paths and cycles
* `path_det_succ_succ`, `path_signature_succ_succ`: the three-term recursion and the signature
  step for paths, as node additions.
* `cycle_det`: the determinant of every cycle, as an edge addition to a path.
-/

open Matrix

namespace MixedSignCoxeter

/-! ### Determinant identities over any commutative ring -/

section Ring

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `A` bordered by one new row `v`, column `u` and corner `d`. -/
def border (A : Matrix n n R) (u v : n → R) (d : R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit u) (Matrix.replicateRow Unit v)
    (Matrix.of fun _ _ => d)

/-- The part of the border determinant that needs `det A` to be cancellable. -/
private lemma det_border_mul_det (A : Matrix n n R) (u v : n → R) (d : R) :
    (border A u v d).det * A.det = (d * A.det - v ⬝ᵥ (A.adjugate *ᵥ u)) * A.det := by
  have h : border A u v d *
      Matrix.fromBlocks 1 (Matrix.replicateCol Unit (-(A.adjugate *ᵥ u))) 0
        (Matrix.of fun _ _ => A.det) =
      Matrix.fromBlocks A 0 (Matrix.replicateRow Unit v)
        (Matrix.of fun _ _ => d * A.det - v ⬝ᵥ (A.adjugate *ᵥ u)) := by
    rw [border, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i j
      have h1 : (A *ᵥ (A.adjugate *ᵥ u)) i = A.det * u i := by
        rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]; rfl
      have h2 : (A * Matrix.replicateCol Unit (-(A.adjugate *ᵥ u))) i j =
          -(A *ᵥ (A.adjugate *ᵥ u)) i := by
        
        simp only [Matrix.mul_apply, replicateCol_apply, Pi.neg_apply, mul_neg,
          Finset.sum_neg_distrib]
        rfl
      rw [Matrix.add_apply, h2, h1]
      simp [Matrix.mul_apply, mul_comm]
    · simp
    · ext i j
      simp [Matrix.mul_apply, dotProduct]
      ring
  have := congrArg Matrix.det h
  rwa [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul,
    det_unique (n := Unit), det_unique (n := Unit), of_apply, of_apply, mul_comm A.det] at this

/-- **Node addition, determinant, without inverses.** For any square matrix `A` over any
commutative ring, singular or not,
`det [[A, u], [vᵀ, d]] = d det A - vᵀ adj(A) u`. -/
theorem det_border (A : Matrix n n R) (u v : n → R) (d : R) :
    (border A u v d).det = d * A.det - v ⬝ᵥ (A.adjugate *ᵥ u) := by
  -- Work with `X + A`, whose determinant is monic, cancel it, and set `X = 0`.
  let A' : Matrix n n (Polynomial R) := Matrix.charmatrix (-A)
  have hreg : IsRightRegular A'.det := (Matrix.charpoly_monic (-A)).isRegular.right
  have key := hreg (det_border_mul_det A' (fun i => Polynomial.C (u i))
    (fun i => Polynomial.C (v i)) (Polynomial.C d))
  let φ : Polynomial R →+* R := Polynomial.evalRingHom 0
  have hA : φ.mapMatrix A' = A := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [A', φ]
    · simp [A', φ, hij]
  have hφ := congrArg φ key
  rw [RingHom.map_det, map_sub, map_mul, RingHom.map_det, hA] at hφ
  have h1 : φ.mapMatrix (border A' (fun i => Polynomial.C (u i)) (fun i => Polynomial.C (v i))
      (Polynomial.C d)) = border A u v d := by
    rw [← hA]
    ext (i | i) (j | j) <;> simp [border, φ]
  have h2 : φ ((fun i => Polynomial.C (v i)) ⬝ᵥ (A'.adjugate *ᵥ fun i => Polynomial.C (u i))) =
      v ⬝ᵥ (A.adjugate *ᵥ u) := by
    rw [← hA, ← RingHom.map_adjugate]
    simp [dotProduct, mulVec, φ, Polynomial.eval_finsetSum]
  rw [h1, h2] at hφ
  simpa [φ] using hφ

/-- The symmetric matrix unit `E_ij + E_ji`: the matrix of an edge between `i` and `j`. -/
def edgeUnit (i j : n) : Matrix n n R := Matrix.single i j 1 + Matrix.single j i 1

/-- `A` with row and column `i` deleted. -/
def eraseNode (A : Matrix n n R) (i : n) : Matrix {k // k ≠ i} {k // k ≠ i} R :=
  A.submatrix Subtype.val Subtype.val

/-- `A` with the rows and columns `i` and `j` deleted. -/
def erasePair (A : Matrix n n R) (i j : n) :
    Matrix {k // ¬(k = i ∨ k = j)} {k // ¬(k = i ∨ k = j)} R :=
  A.submatrix Subtype.val Subtype.val

/-- A diagonal entry of the adjugate is the principal minor deleting that node. -/
lemma adjugate_diag_eq_det_eraseNode (A : Matrix n n R) (i : n) :
    A.adjugate i i = (eraseNode A i).det := by
  rw [adjugate_apply, twoBlockTriangular_det' _ (fun k => k = i)]
  · refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul _)
    · have h1 : ∀ (f : Fintype {k // k = i}) (M : Matrix {k // k = i} {k // k = i} R),
          @Matrix.det _ _ f R _ M = M ⟨i, rfl⟩ ⟨i, rfl⟩ :=
        fun f M => det_eq_elem_of_subsingleton M _
      refine (h1 _ _).trans ?_
      simp [toSquareBlockProp, toBlock]
    · congr 1
      ext a b
      simp [toSquareBlockProp, toBlock, eraseNode, a.2]
  · rintro a rfl b hb
    simp [hb]

/-- Replacing rows `i, j` by `e_j, e_i` leaves minus the minor deleting both nodes. -/
private lemma det_swap_rows (A : Matrix n n R) {i j : n} (hij : i ≠ j) :
    ((A.updateRow j (Pi.single i 1)).updateRow i (Pi.single j 1)).det =
      -(erasePair A i j).det := by
  set M := (A.updateRow j (Pi.single i 1)).updateRow i (Pi.single j 1)
  have hMi : M i = Pi.single j 1 := by simp [M]
  have hMj : M j = Pi.single i 1 := by simp [M, hij.symm]
  rw [twoBlockTriangular_det' M (fun k => k = i ∨ k = j)]
  · have h1 : (toSquareBlockProp M fun k => k = i ∨ k = j).det = -1 := by
      let e : Fin 2 ≃ {k // k = i ∨ k = j} :=
        { toFun := ![⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]
          invFun := fun k => if k.1 = i then 0 else 1
          left_inv := fun a => by fin_cases a <;> simp [hij.symm]
          right_inv := fun k => by
            rcases k with ⟨k, rfl | rfl⟩
            · simp
            · simp [hij.symm] }
      rw [← det_submatrix_equiv_self e, det_fin_two]
      simp [toSquareBlockProp, toBlock, e, hMi, hMj, hij, hij.symm]
    rw [h1, neg_one_mul]
    congr 1
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    have ha := not_or.mp a.2
    simp [toSquareBlockProp, toBlock, erasePair, M, ha.1, ha.2]
  · rintro a (rfl | rfl) b hb
    · rw [hMi]; simp [(not_or.mp hb).2]
    · rw [hMj]; simp [(not_or.mp hb).1]

/-- **Edge addition, determinant, without inverses.** For any square matrix `A` over any
commutative ring, singular or not, and `i ≠ j`,
`det (A + x (E_ij + E_ji)) = det A + x (adj(A)_ij + adj(A)_ji) - x² det A_{∖{i, j}}`. -/
theorem det_add_edgeUnit (A : Matrix n n R) {i j : n} (hij : i ≠ j) (x : R) :
    (A + x • edgeUnit i j).det =
      A.det + x * (A.adjugate i j + A.adjugate j i) - x ^ 2 * (erasePair A i j).det := by
  have h : A + x • edgeUnit i j =
      (A.updateRow i (A i + x • Pi.single j 1)).updateRow j (A j + x • Pi.single i 1) := by
    ext a b
    by_cases ha : a = j
    · subst ha
      simp [edgeUnit, Matrix.single_apply, Pi.single_apply, hij, eq_comm]
    · by_cases ha' : a = i
      · subst ha'
        simp [edgeUnit, Matrix.single_apply, Pi.single_apply, ha, hij.symm, eq_comm]
      · simp [edgeUnit, ha, ha', Ne.symm ha, Ne.symm ha']
  have hself : (A.updateRow i (A i + x • Pi.single j 1)).updateRow j (A j) =
      A.updateRow i (A i + x • Pi.single j 1) := by
    conv_lhs => rw [show A j = (A.updateRow i (A i + x • Pi.single j 1)) j by simp [hij.symm]]
    exact updateRow_eq_self _ _
  have hself' : (A.updateRow j (Pi.single i 1)).updateRow i (A i) =
      A.updateRow j (Pi.single i 1) := by
    conv_lhs => rw [show A i = (A.updateRow j (Pi.single i 1)) i by simp [hij]]
    exact updateRow_eq_self _ _
  rw [h, det_updateRow_add, hself, det_updateRow_add, updateRow_eq_self, det_updateRow_smul,
    det_updateRow_smul, updateRow_comm _ hij, det_updateRow_add, hself', det_updateRow_smul,
    det_swap_rows A hij, ← adjugate_apply, ← adjugate_apply]
  ring

/-- Characteristic matrices commute with deleting nodes. -/
lemma charmatrix_submatrix_val (A : Matrix n n R) (p : n → Prop) [DecidablePred p] :
    A.charmatrix.submatrix (Subtype.val : {k // p k} → n) Subtype.val =
      (A.submatrix (Subtype.val : {k // p k} → n) Subtype.val).charmatrix := by
  ext1 a b
  by_cases hab : a = b
  · subst hab; simp
  · simp [charmatrix_apply_ne, hab, Subtype.val_injective.ne hab]

open Polynomial in
/-- **Node addition, characteristic polynomial.**
`χ_{A'} = (X - d) χ_A - vᵀ adj(X - A) u`. -/
theorem charpoly_border (A : Matrix n n R) (u v : n → R) (d : R) :
    (border A u v d).charpoly = (X - C d) * A.charpoly -
      (fun i => C (v i)) ⬝ᵥ (A.charmatrix.adjugate *ᵥ fun i => C (u i)) := by
  have h : (border A u v d).charmatrix =
      border A.charmatrix (fun i => -C (u i)) (fun i => -C (v i)) (X - C d) := by
    rw [border, charmatrix_fromBlocks]
    ext1 (i | i) (j | j) <;> simp [border]
  have hu : (fun i => -C (u i)) = -(fun i => C (u i)) := rfl
  have hv : (fun i => -C (v i)) = -(fun i => C (v i)) := rfl
  rw [Matrix.charpoly, h, det_border, hu, hv, mulVec_neg, neg_dotProduct_neg]
  rfl

/-- The same identity at a number `t`, in the convention `det (A - t I)`. -/
theorem det_border_sub_smul_one (A : Matrix n n R) (u v : n → R) (d t : R) :
    (border A u v d - t • 1).det = (d - t) * (A - t • 1).det -
      v ⬝ᵥ ((A - t • (1 : Matrix n n R)).adjugate *ᵥ u) := by
  rw [← det_border]
  congr 1
  ext (i | i) (j | j) <;> simp [border, Matrix.one_apply]

open Polynomial in
/-- **One new edge to one old node.** If the new node meets only node `i`, with entry `a`, then
`χ_{A'} = (X - d) χ_A - a² χ_{A ∖ i}`. -/
theorem charpoly_border_single (A : Matrix n n R) (i : n) (a d : R) :
    (border A (Pi.single i a) (Pi.single i a) d).charpoly =
      (X - C d) * A.charpoly - C (a ^ 2) * (eraseNode A i).charpoly := by
  have hs : (fun k => C ((Pi.single i a : n → R) k)) = Pi.single i (C a) := by
    ext1 k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [charpoly_border, hs, single_dotProduct, mulVec_single]
  have : (eraseNode A i).charpoly = A.charmatrix.adjugate i i := by
    rw [adjugate_diag_eq_det_eraseNode, eraseNode, eraseNode, charmatrix_submatrix_val]; rfl
  rw [this]
  simp [pow_two]
  ring

open Polynomial in
/-- **Edge addition, characteristic polynomial.** For `i ≠ j`,
`χ_{A + x(E_ij + E_ji)} = χ_A - x (adj(X - A)_ij + adj(X - A)_ji) - x² χ_{A ∖ {i, j}}`. -/
theorem charpoly_add_edgeUnit (A : Matrix n n R) {i j : n} (hij : i ≠ j) (x : R) :
    (A + x • edgeUnit i j).charpoly = A.charpoly -
      C x * (A.charmatrix.adjugate i j + A.charmatrix.adjugate j i) -
      C (x ^ 2) * (erasePair A i j).charpoly := by
  have h : (A + x • edgeUnit i j).charmatrix = A.charmatrix + (-C x) • edgeUnit i j := by
    ext1 a b
    simp only [charmatrix_apply, Matrix.add_apply, Matrix.smul_apply, edgeUnit,
      Matrix.single_apply, smul_eq_mul]
    split_ifs <;> simp <;> ring
  have h2 : (erasePair A i j).charpoly = (erasePair A.charmatrix i j).det := by
    rw [erasePair, erasePair, charmatrix_submatrix_val]; rfl
  rw [Matrix.charpoly, h, det_add_edgeUnit _ hij, h2, C_pow, Matrix.charpoly]
  ring

end Ring

/-! ### Real symmetric forms: Schur complement, signature, eigenvalues -/

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
lemma isHermitian_border {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : n → ℝ) (d : ℝ) :
    (border A u u d).IsHermitian := by
  ext (i | i) (j | j)
  · simpa [border] using congrFun (congrFun hA i) j
  all_goals simp [border]

omit [Fintype n] in
lemma isHermitian_add_edgeUnit {A : Matrix n n ℝ} (hA : A.IsHermitian) (i j : n) (x : ℝ) :
    (A + x • edgeUnit i j).IsHermitian := by
  refine hA.add ?_
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul, edgeUnit,
    transpose_add, transpose_single, transpose_single, add_comm]

/-- Node addition with the Schur complement: `det A' = det A · (d - vᵀ A⁻¹ u)`. -/
theorem det_border_schur (A : Matrix n n ℝ) (hA : A.det ≠ 0) (u v : n → ℝ) (d : ℝ) :
    (border A u v d).det = A.det * (d - v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [det_border, inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp

/-- The inertia of the `1 × 1` form `s`: `(1, 0, 0)`, `(0, 1, 0)` or `(0, 0, 1)` according as
`s > 0`, `s < 0` or `s = 0`. -/
noncomputable def signInertia (s : ℝ) : ℕ × ℕ × ℕ :=
  (if 0 < s then 1 else 0, if s < 0 then 1 else 0, if s = 0 then 1 else 0)

lemma signInertia_of_pos {s : ℝ} (h : 0 < s) : signInertia s = (1, 0, 0) := by
  simp [signInertia, h, h.not_gt, h.ne']

lemma signInertia_of_neg {s : ℝ} (h : s < 0) : signInertia s = (0, 1, 0) := by
  simp [signInertia, h, h.not_gt, h.ne]

lemma signInertia_zero : signInertia 0 = (0, 0, 1) := by simp [signInertia]

/-- **Node addition, signature.** If `A` is symmetric with `det A ≠ 0`, bordering it by `u` and
`d` adds one eigenvalue sign: that of the Schur complement `s = d - uᵀ A⁻¹ u`. -/
theorem inertia_border {A : Matrix n n ℝ} (hA : A.IsHermitian) (hdet : A.det ≠ 0)
    (u : n → ℝ) (d : ℝ) :
    inertia (border A u u d) = inertia A + signInertia (d - u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  have hD : (Matrix.of fun _ _ => d : Matrix Unit Unit ℝ).IsHermitian := by ext; simp
  have h := haynsworth hA hD hdet (Matrix.replicateCol Unit u)
  rw [transpose_replicateCol] at h
  rw [border, h]
  congr 1
  have hs : (Matrix.of fun _ _ => d : Matrix Unit Unit ℝ) -
      Matrix.replicateRow Unit u * A⁻¹ * Matrix.replicateCol Unit u =
      Matrix.diagonal fun _ => d - u ⬝ᵥ (A⁻¹ *ᵥ u) := by
    ext a b
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, dotProduct, mulVec]
  rw [hs, inertia_diagonal]
  simp only [signInertia, Finset.card_filter, Finset.univ_unique, Finset.sum_singleton]

/-- **Node addition, interlacing of the counts.** With no hypothesis on `A` (it may be
singular), the numbers of positive and of negative eigenvalues each stay the same or go up by
one. -/
theorem inertia_border_bounds (A : Matrix n n ℝ) (u v : n → ℝ) (d : ℝ) :
    ((inertia A).1 ≤ (inertia (border A u v d)).1 ∧
      (inertia (border A u v d)).1 ≤ (inertia A).1 + 1) ∧
    ((inertia A).2.1 ≤ (inertia (border A u v d)).2.1 ∧
      (inertia (border A u v d)).2.1 ≤ (inertia A).2.1 + 1) := by
  let f : (n → ℝ) →ₗ[ℝ] (n ⊕ Unit → ℝ) :=
    { toFun := fun x => Sum.elim x 0
      map_add' := fun x y => by ext (i | i) <;> simp
      map_smul' := fun c x => by ext (i | i) <;> simp }
  have hf : Function.Injective f := fun x y h => funext fun i => congrFun h (Sum.inl i)
  have hQ : (border A u v d).toQuadraticForm'.comp f = A.toQuadraticForm' := by
    ext x
    change (border A u v d).toQuadraticForm' (Sum.elim x 0) = _
    rw [toQuadraticForm'_apply_dotProduct, toQuadraticForm'_apply_dotProduct]
    simp [border, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 := sigPos_comp_bounds (border A u v d).toQuadraticForm' f hf
  have h2 := sigPos_comp_bounds (-(border A u v d).toQuadraticForm') f hf
  have hneg : (-(border A u v d).toQuadraticForm').comp f = -A.toQuadraticForm' := by
    rw [← hQ]; rfl
  rw [hQ] at h1
  rw [hneg, sigPos_neg, sigPos_neg] at h2
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_unit] at h1 h2
  simp only [inertia]
  omega

omit [Fintype n] in
lemma border_sub_smul_one (A : Matrix n n ℝ) (u v : n → ℝ) (d t : ℝ) :
    border A u v d - t • (1 : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ) =
      border (A - t • (1 : Matrix n n ℝ)) u v (d - t) := by
  ext (i | i) (j | j) <;> simp [border, Matrix.one_apply]

/-- **Cauchy interlacing for node addition.** For every threshold `t`, the number of
eigenvalues above `t`, and the number below `t`, each stay the same or go up by one. -/
theorem eigenvalues_border_interlace {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : n → ℝ)
    (d t : ℝ) :
    let hB := isHermitian_border hA u d
    ((Finset.univ.filter fun i => t < hA.eigenvalues i).card ≤
        (Finset.univ.filter fun i => t < hB.eigenvalues i).card ∧
      (Finset.univ.filter fun i => t < hB.eigenvalues i).card ≤
        (Finset.univ.filter fun i => t < hA.eigenvalues i).card + 1) ∧
    ((Finset.univ.filter fun i => hA.eigenvalues i < t).card ≤
        (Finset.univ.filter fun i => hB.eigenvalues i < t).card ∧
      (Finset.univ.filter fun i => hB.eigenvalues i < t).card ≤
        (Finset.univ.filter fun i => hA.eigenvalues i < t).card + 1) := by
  intro hB
  have h := inertia_border_bounds (A - t • (1 : Matrix n n ℝ)) u u (d - t)
  rwa [← border_sub_smul_one, inertia_sub_smul_one hA, inertia_sub_smul_one hB] at h

/-- `det (A - t I) = ∏ (λ_j - t)`. -/
lemma det_sub_smul_one_eq_prod {A : Matrix n n ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (A - t • (1 : Matrix n n ℝ)).det = ∏ j, (hA.eigenvalues j - t) := by
  obtain ⟨P, -, -, h1, h, -⟩ := exists_congr_diagonal hA
  have h' : A - t • (1 : Matrix n n ℝ) =
      Pᵀ * Matrix.diagonal (fun i => hA.eigenvalues i - t) * P := by
    have hd : Matrix.diagonal (fun i => hA.eigenvalues i - t) =
        Matrix.diagonal hA.eigenvalues - t • (1 : Matrix n n ℝ) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, ← h, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, h1]
  have hP : P.det * P.det = 1 := by
    have := congrArg Matrix.det h1
    rwa [det_mul, det_transpose, det_one] at this
  rw [h', det_mul, det_mul, det_transpose, det_diagonal]
  linear_combination (∏ j, (hA.eigenvalues j - t)) * hP

/-- `t` is an eigenvalue of `A` exactly when `det (A - t I) = 0`. -/
lemma exists_eigenvalue_eq_iff {A : Matrix n n ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (∃ j, hA.eigenvalues j = t) ↔ (A - t • (1 : Matrix n n ℝ)).det = 0 := by
  rw [det_sub_smul_one_eq_prod hA, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- The secular function of a node addition: `d - t - ∑ⱼ (vⱼ · u)² / (λⱼ - t)`, where
`(λⱼ, vⱼ)` are the eigenpairs of `A` (orthonormal eigenvectors). -/
noncomputable def secular {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : n → ℝ) (d t : ℝ) : ℝ :=
  d - t - ∑ j, (∑ i, hA.eigenvectorBasis j i * u i) ^ 2 / (hA.eigenvalues j - t)

/-- The Schur complement of `A - t I` is the secular function. -/
theorem schur_sub_smul_one_eq_secular {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : n → ℝ)
    (d t : ℝ) (ht : ∀ j, hA.eigenvalues j ≠ t) :
    d - t - u ⬝ᵥ ((A - t • (1 : Matrix n n ℝ))⁻¹ *ᵥ u) = secular hA u d t := by
  obtain ⟨P, -, h0, h1, h, hP⟩ := exists_congr_diagonal hA
  set w : n → ℝ := fun j => hA.eigenvalues j - t
  have hw : ∀ j, w j ≠ 0 := fun j => sub_ne_zero.mpr (ht j)
  have h' : A - t • (1 : Matrix n n ℝ) = Pᵀ * Matrix.diagonal w * P := by
    have hd : Matrix.diagonal w = Matrix.diagonal hA.eigenvalues - t • (1 : Matrix n n ℝ) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, ← h, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, h1]
  have hdd : Matrix.diagonal w * Matrix.diagonal w⁻¹ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun j => mul_inv_cancel₀ (hw j))
  have hinv : (A - t • (1 : Matrix n n ℝ))⁻¹ = Pᵀ * Matrix.diagonal w⁻¹ * P := by
    refine inv_eq_right_inv ?_
    rw [h', show Pᵀ * Matrix.diagonal w * P * (Pᵀ * Matrix.diagonal w⁻¹ * P) =
      Pᵀ * (Matrix.diagonal w * (P * Pᵀ) * Matrix.diagonal w⁻¹) * P by
        simp only [Matrix.mul_assoc], h0, Matrix.mul_one, hdd, Matrix.mul_one, h1]
  have hu : u ⬝ᵥ ((Pᵀ * Matrix.diagonal w⁻¹ * P) *ᵥ u) =
      (P *ᵥ u) ⬝ᵥ (Matrix.diagonal w⁻¹ *ᵥ (P *ᵥ u)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Pᵀ, vecMul_transpose]
  rw [hinv, hu, secular]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hP, Pi.inv_apply, div_eq_mul_inv]
  ring

/-- **Node addition, characteristic polynomial through the spectrum.** Away from the spectrum
of `A`, `det (A' - t I) = ∏ⱼ (λⱼ - t) · secular(t)`. -/
theorem det_border_sub_eq_secular {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : n → ℝ)
    (d t : ℝ) (ht : ∀ j, hA.eigenvalues j ≠ t) :
    (border A u u d - t • (1 : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ)).det =
      (∏ j, (hA.eigenvalues j - t)) * secular hA u d t := by
  have hdet : (A - t • (1 : Matrix n n ℝ)).det ≠ 0 := fun h0 => by
    obtain ⟨j, hj⟩ := (exists_eigenvalue_eq_iff hA t).mpr h0
    exact ht j hj
  rw [border_sub_smul_one, det_border_schur _ hdet, schur_sub_smul_one_eq_secular hA u d t ht,
    det_sub_smul_one_eq_prod hA]

/-- **The secular equation.** If `t` is not an eigenvalue of `A`, then `t` is an eigenvalue of
the bordered matrix exactly when `d - t - ∑ⱼ (vⱼ · u)² / (λⱼ - t) = 0`. -/
theorem eigenvalue_border_iff_secular {A : Matrix n n ℝ} (hA : A.IsHermitian) (u : n → ℝ)
    (d t : ℝ) (ht : ∀ j, hA.eigenvalues j ≠ t) :
    (∃ k, (isHermitian_border hA u d).eigenvalues k = t) ↔ secular hA u d t = 0 := by
  rw [exists_eigenvalue_eq_iff, det_border_sub_eq_secular hA u d t ht, mul_eq_zero,
    or_iff_right (Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (ht j))]

/-! #### Adding an edge -/

/-- The `n × 2` matrix with columns `e_i, e_j`. -/
private def edgeCols (i j : n) : Matrix n (Fin 2) ℝ :=
  Matrix.of fun k => ![if k = i then 1 else 0, if k = j then 1 else 0]

private lemma edgeCols_conj (M : Matrix n n ℝ) (i j : n) :
    (edgeCols i j)ᵀ * M * edgeCols i j = !![M i i, M i j; M j i, M j j] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [edgeCols, Matrix.mul_apply]

omit [Fintype n] in
private lemma edgeCols_mul_swap (i j : n) (y : ℝ) :
    edgeCols i j * !![0, y; y, 0] * (edgeCols i j)ᵀ = y • edgeUnit i j := by
  ext a b
  have hab : ∀ p q : n, (p = q) = (q = p) := fun p q => propext eq_comm
  simp only [edgeCols, edgeUnit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, hab i a,
    hab j a, hab i b, hab j b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul]
  clear hab
  split_ifs <;> grind

/-- **Edge addition, determinant, `2 × 2` form.** If `det A ≠ 0`, adding `x (E_ij + E_ji)`
multiplies the determinant by `det K`, `K = [[1 + x a, x d], [x b, 1 + x a]]` with
`a = (A⁻¹)_ij`, `b = (A⁻¹)_ii`, `d = (A⁻¹)_jj` (for symmetric `A`). -/
theorem det_add_edgeUnit_eq_mul_det {A : Matrix n n ℝ} (hA : A.IsHermitian) (hdet : A.det ≠ 0)
    (i j : n) (x : ℝ) :
    (A + x • edgeUnit i j).det = A.det *
      !![1 + x * A⁻¹ i j, x * A⁻¹ j j; x * A⁻¹ i i, 1 + x * A⁻¹ i j].det := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hsym : A⁻¹ j i = A⁻¹ i j := by
    simpa using congrFun (congrFun hA.inv i) j
  rw [← edgeCols_mul_swap, Matrix.mul_assoc, det_add_mul _ _ hu]
  congr 2
  rw [show !![0, x; x, 0] * (edgeCols i j)ᵀ * A⁻¹ * edgeCols i j =
    !![0, x; x, 0] * ((edgeCols i j)ᵀ * A⁻¹ * edgeCols i j) by simp only [Matrix.mul_assoc],
    edgeCols_conj]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hsym]

/-- The inertia of the hyperbolic plane `[[0, y], [y, 0]]`, `y ≠ 0`, is `(1, 1, 0)`. -/
lemma inertia_hyperbolic {y : ℝ} (hy : y ≠ 0) : inertia !![0, y; y, 0] = (1, 1, 0) := by
  have h : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, y; y, 0] * !![1, 1; 1, -1] =
      Matrix.diagonal ![2 * y, -(2 * y)] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [← inertia_congr _ !![1, 1; 1, -1] (by rw [det_fin_two]; norm_num), h, inertia_diagonal]
  simp only [Finset.card_filter, Fin.sum_univ_two]
  rcases lt_or_gt_of_ne hy with h | h
  · have h2 : 2 * y < 0 := by linarith
    simp [h2, h2.not_gt, hy]
  · have h2 : 0 < 2 * y := by linarith
    simp [h2, h2.not_gt, hy]

/-- **Edge addition, signature.** For symmetric `A` with `det A ≠ 0` and `x ≠ 0`,
`In (A + x (E_ij + E_ji)) + (1, 1, 0) = In A + In L`, where
`L = [[-(A⁻¹)_ii, -1/x - (A⁻¹)_ij], [-1/x - (A⁻¹)_ij, -(A⁻¹)_jj]]`. -/
theorem inertia_add_edgeUnit {A : Matrix n n ℝ} (hA : A.IsHermitian) (hdet : A.det ≠ 0)
    (i j : n) {x : ℝ} (hx : x ≠ 0) :
    inertia (A + x • edgeUnit i j) + (1, 1, 0) = inertia A +
      inertia !![-A⁻¹ i i, -1 / x - A⁻¹ i j; -1 / x - A⁻¹ i j, -A⁻¹ j j] := by
  have hsym : A⁻¹ j i = A⁻¹ i j := by
    simpa using congrFun (congrFun hA.inv i) j
  set D : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1 / x; -1 / x, 0]
  have hy : -1 / x ≠ 0 := div_ne_zero (by norm_num) hx
  have hD : D.IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [D]
  have hDdet : D.det ≠ 0 := by
    rw [det_fin_two]; simpa [D] using hx
  have hDinv : D⁻¹ = !![0, -x; -x, 0] := by
    refine inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  have h1 := haynsworth hA hD hdet (edgeCols i j)
  have h2 := haynsworth₂₂ hA hD hDdet (edgeCols i j)
  rw [edgeCols_conj, hsym] at h1
  rw [hDinv, edgeCols_mul_swap, neg_smul, sub_neg_eq_add, inertia_hyperbolic hy] at h2
  rw [add_comm, ← h2, h1]
  congr 2
  ext a b
  fin_cases a <;> fin_cases b <;> simp [D]

omit [DecidableEq n] in
private lemma finrank_le_ker_add_one (f : (n → ℝ) →ₗ[ℝ] ℝ) :
    Module.finrank ℝ (n → ℝ) ≤ Module.finrank ℝ (LinearMap.ker f) + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  have h1 := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_self] at h1
  omega

private lemma edge_count_le (A : Matrix n n ℝ) (i j : n) (x : ℝ) :
    (inertia (A + x • edgeUnit i j)).1 ≤ (inertia A).1 + 1 ∧
      (inertia (A + x • edgeUnit i j)).2.1 ≤ (inertia A).2.1 + 1 := by
  have hq : ∀ v : n → ℝ, (A + x • edgeUnit i j).toQuadraticForm' v =
      A.toQuadraticForm' v + 2 * x * (v i * v j) := by
    intro v
    rw [toQuadraticForm'_apply_dotProduct, toQuadraticForm'_apply_dotProduct, add_mulVec,
      dotProduct_add, smul_mulVec, dotProduct_smul, edgeUnit, add_mulVec, dotProduct_add]
    simp only [single_mulVec, one_mul, smul_eq_mul]
    simp [Function.update_apply, dotProduct]
    ring
  let f : ℝ → (n → ℝ) →ₗ[ℝ] ℝ := fun ε => LinearMap.proj i - ε • LinearMap.proj j
  have hf : ∀ ε v, v ∈ LinearMap.ker (f ε) → v i = ε * v j := fun ε v hv => by
    simpa [f, sub_eq_zero] using hv
  rcases le_total 0 x with hx | hx
  · refine ⟨sigPos_le_add_of_le_on _ (finrank_le_ker_add_one (f (-1))) fun v hv => ?_,
      sigNeg_le_add_of_le_on _ (finrank_le_ker_add_one (f 1)) fun v hv => ?_⟩ <;>
    · rw [hq, hf _ v hv]
      nlinarith [mul_nonneg hx (sq_nonneg (v j))]
  · refine ⟨sigPos_le_add_of_le_on _ (finrank_le_ker_add_one (f 1)) fun v hv => ?_,
      sigNeg_le_add_of_le_on _ (finrank_le_ker_add_one (f (-1))) fun v hv => ?_⟩ <;>
    · rw [hq, hf _ v hv]
      nlinarith [mul_nonneg (neg_nonneg.mpr hx) (sq_nonneg (v j))]

/-- **Edge addition, interlacing of the counts.** With no hypothesis on `A`, changing one edge
moves the numbers of positive and of negative eigenvalues by at most one, up or down. -/
theorem inertia_add_edgeUnit_bounds (A : Matrix n n ℝ) (i j : n) (x : ℝ) :
    ((inertia (A + x • edgeUnit i j)).1 ≤ (inertia A).1 + 1 ∧
      (inertia A).1 ≤ (inertia (A + x • edgeUnit i j)).1 + 1) ∧
    ((inertia (A + x • edgeUnit i j)).2.1 ≤ (inertia A).2.1 + 1 ∧
      (inertia A).2.1 ≤ (inertia (A + x • edgeUnit i j)).2.1 + 1) := by
  have h1 := edge_count_le A i j x
  have h2 := edge_count_le (A + x • edgeUnit i j) i j (-x)
  rw [neg_smul, add_neg_cancel_right] at h2
  exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩

/-- **Interlacing for edge addition.** For every threshold `t`, changing one edge moves the
number of eigenvalues above `t`, and the number below `t`, by at most one. -/
theorem eigenvalues_add_edgeUnit_interlace {A : Matrix n n ℝ} (hA : A.IsHermitian) (i j : n)
    (x t : ℝ) :
    let hB := isHermitian_add_edgeUnit hA i j x
    ((Finset.univ.filter fun k => t < hB.eigenvalues k).card ≤
        (Finset.univ.filter fun k => t < hA.eigenvalues k).card + 1 ∧
      (Finset.univ.filter fun k => t < hA.eigenvalues k).card ≤
        (Finset.univ.filter fun k => t < hB.eigenvalues k).card + 1) ∧
    ((Finset.univ.filter fun k => hB.eigenvalues k < t).card ≤
        (Finset.univ.filter fun k => hA.eigenvalues k < t).card + 1 ∧
      (Finset.univ.filter fun k => hA.eigenvalues k < t).card ≤
        (Finset.univ.filter fun k => hB.eigenvalues k < t).card + 1) := by
  intro hB
  have h := inertia_add_edgeUnit_bounds (A - t • (1 : Matrix n n ℝ)) i j x
  rwa [sub_add_eq_add_sub, inertia_sub_smul_one hA, inertia_sub_smul_one hB] at h

end Real

/-! ### The two growth steps on cosine graphs -/

namespace CosineCoxeterGraph

variable {n : ℕ}

/-- Two cosine graphs with the same signs and cosines are equal. -/
protected lemma ext' {Γ Δ : CosineCoxeterGraph n} (hs : ∀ i, Γ.sign i = Δ.sign i)
    (hc : ∀ i j, Γ.cosine i j = Δ.cosine i j) : Γ = Δ := by
  cases Γ; cases Δ
  obtain rfl := funext hs
  obtain rfl := funext fun i => funext (hc i)
  rfl

lemma toBilinearForm_isHermitian (Γ : CosineCoxeterGraph n) : Γ.toBilinearForm.IsHermitian :=
  Γ.toReflectionSystem.B_isHermitian

/-- Graphs with the same form give the same reflection system. -/
lemma toReflectionSystem_eq_of_form {Γ Δ : CosineCoxeterGraph n}
    (h : Γ.toBilinearForm = Δ.toBilinearForm) : Γ.toReflectionSystem = Δ.toReflectionSystem := by
  unfold toReflectionSystem
  congr

/-- One node of sign `s`. -/
def singleNode (s : Sign) : CosineCoxeterGraph 1 where
  sign _ := s
  cosine _ _ := 0
  cosine_symm _ _ := rfl
  neg_one_le_cosine _ _ := by norm_num
  cosine_le_one _ _ := by norm_num

/-- **Node addition**: a new last node of sign `s`, joined to old node `i` with cosine `c i`
(`c i = 0` for no edge). -/
def addNode (Γ : CosineCoxeterGraph n) (s : Sign) (c : Fin n → ℝ)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) : CosineCoxeterGraph (n + 1) where
  sign := Fin.lastCases s Γ.sign
  cosine := Fin.lastCases (Fin.lastCases 0 c) fun i => Fin.lastCases (c i) (Γ.cosine i)
  cosine_symm i j := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [Γ.cosine_symm]
  neg_one_le_cosine i j := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [Γ.neg_one_le_cosine, hc]
  cosine_le_one i j := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [Γ.cosine_le_one, hc]

/-- **Edge addition**: the edge between `i ≠ j` gets cosine `c` (it had cosine `0` if it was
absent). -/
def setEdge (Γ : CosineCoxeterGraph n) (i j : Fin n) (c : ℝ) (hc : -1 ≤ c ∧ c ≤ 1) :
    CosineCoxeterGraph n where
  sign := Γ.sign
  cosine a b := if a = i ∧ b = j ∨ a = j ∧ b = i then c else Γ.cosine a b
  cosine_symm a b := by
    rw [Γ.cosine_symm a b]
    exact if_congr (by tauto) rfl rfl
  neg_one_le_cosine a b := by split_ifs; exacts [hc.1, Γ.neg_one_le_cosine a b]
  cosine_le_one a b := by split_ifs; exacts [hc.2, Γ.cosine_le_one a b]

section addNode

variable (Γ : CosineCoxeterGraph n) (s : Sign) (c : Fin n → ℝ) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1)

@[simp] lemma addNode_sign_castSucc (i : Fin n) :
    (Γ.addNode s c hc).sign i.castSucc = Γ.sign i := by simp [addNode]
@[simp] lemma addNode_sign_last : (Γ.addNode s c hc).sign (Fin.last n) = s := by simp [addNode]
@[simp] lemma addNode_cosine_castSucc (i j : Fin n) :
    (Γ.addNode s c hc).cosine i.castSucc j.castSucc = Γ.cosine i j := by simp [addNode]
@[simp] lemma addNode_cosine_last (i : Fin n) :
    (Γ.addNode s c hc).cosine i.castSucc (Fin.last n) = c i := by simp [addNode]
@[simp] lemma addNode_cosine_last' (i : Fin n) :
    (Γ.addNode s c hc).cosine (Fin.last n) i.castSucc = c i := by simp [addNode]
@[simp] lemma addNode_cosine_last_last :
    (Γ.addNode s c hc).cosine (Fin.last n) (Fin.last n) = 0 := by simp [addNode]

/-- The old nodes and the new one. -/
def growEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv

@[simp] lemma growEquiv_inl (i : Fin n) : growEquiv n (Sum.inl i) = i.castSucc := rfl
@[simp] lemma growEquiv_inr (x : Unit) : growEquiv n (Sum.inr x) = Fin.last n := rfl

/-- The form of the grown graph is the old form bordered by `u = -2c` and `2δ`. -/
theorem addNode_toBilinearForm_submatrix :
    (Γ.addNode s c hc).toBilinearForm.submatrix (growEquiv n) (growEquiv n) =
      border Γ.toBilinearForm (fun i => -2 * c i) (fun i => -2 * c i) (2 * s.toReal) := by
  ext (i | i) (j | j)
  · simp [toBilinearForm, border]
  · simp [toBilinearForm, border]
  · simp [toBilinearForm, border, (Fin.castSucc_ne_last _).symm]
  · simp [toBilinearForm, border]

private lemma quad_scale (M : Matrix (Fin n) (Fin n) ℝ) :
    (fun i => -2 * c i) ⬝ᵥ (M *ᵥ fun i => -2 * c i) = 4 * (c ⬝ᵥ (M *ᵥ c)) := by
  have : (fun i => -2 * c i) = (-2 : ℝ) • c := rfl
  rw [this, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
  norm_num

/-- **Node addition, determinant**, for every form, singular or not:
`det B' = 2δ det B - 4 cᵀ adj(B) c`. -/
theorem addNode_det : (Γ.addNode s c hc).toBilinearForm.det =
    2 * s.toReal * Γ.toBilinearForm.det - 4 * (c ⬝ᵥ (Γ.toBilinearForm.adjugate *ᵥ c)) := by
  rw [← det_submatrix_equiv_self (growEquiv n), addNode_toBilinearForm_submatrix, det_border,
    quad_scale]

/-- The Schur complement `s = 2δ - 4 cᵀ B⁻¹ c`, the pivot of the new node. -/
noncomputable def newPivot : ℝ := 2 * s.toReal - 4 * (c ⬝ᵥ (Γ.toBilinearForm⁻¹ *ᵥ c))

/-- `det B' = det B · s`. -/
theorem addNode_det_eq_mul_newPivot (hdet : Γ.toBilinearForm.det ≠ 0) :
    (Γ.addNode s c hc).toBilinearForm.det = Γ.toBilinearForm.det * Γ.newPivot s c := by
  rw [← det_submatrix_equiv_self (growEquiv n), addNode_toBilinearForm_submatrix,
    det_border_schur _ hdet, quad_scale, newPivot]

/-- **Node addition, signature**: if `det B ≠ 0`, the new signature is the old one plus the sign
of the new pivot. -/
theorem addNode_signature (hdet : Γ.toBilinearForm.det ≠ 0) :
    (Γ.addNode s c hc).toReflectionSystem.signature =
      Γ.toReflectionSystem.signature + signInertia (Γ.newPivot s c) := by
  rw [ReflectionSystem.signature_eq_inertia, ReflectionSystem.signature_eq_inertia,
    toReflectionSystem_B, toReflectionSystem_B, ← inertia_submatrix _ (growEquiv n),
    addNode_toBilinearForm_submatrix, inertia_border Γ.toBilinearForm_isHermitian hdet,
    quad_scale, newPivot]

/-- The same rule read off the two determinants: the added sign is that of `det B · det B'`. -/
theorem addNode_signature_of_det (hdet : Γ.toBilinearForm.det ≠ 0) :
    (Γ.addNode s c hc).toReflectionSystem.signature = Γ.toReflectionSystem.signature +
      signInertia (Γ.toBilinearForm.det * (Γ.addNode s c hc).toBilinearForm.det) := by
  rw [Γ.addNode_signature s c hc hdet, Γ.addNode_det_eq_mul_newPivot s c hc hdet, ← mul_assoc]
  have h : 0 < Γ.toBilinearForm.det * Γ.toBilinearForm.det := mul_self_pos.mpr hdet
  simp only [signInertia, mul_pos_iff_of_pos_left h, mul_neg_iff, h, h.not_gt, true_and,
    false_and, or_false, mul_eq_zero, h.ne', false_or]

/-- **Node addition without the hypothesis `det B ≠ 0`**: the numbers of positive and negative
eigenvalues each stay the same or go up by one. -/
theorem addNode_eigenCount_bounds :
    let S := Γ.toReflectionSystem
    let S' := (Γ.addNode s c hc).toReflectionSystem
    (S.posEigenCount ≤ S'.posEigenCount ∧ S'.posEigenCount ≤ S.posEigenCount + 1) ∧
      (S.negEigenCount ≤ S'.negEigenCount ∧ S'.negEigenCount ≤ S.negEigenCount + 1) := by
  intro S S'
  have h := inertia_border_bounds Γ.toBilinearForm (fun i => -2 * c i) (fun i => -2 * c i)
    (2 * s.toReal)
  rw [← addNode_toBilinearForm_submatrix Γ s c hc, inertia_submatrix,
    ← toReflectionSystem_B, ← toReflectionSystem_B, ← ReflectionSystem.signature_eq_inertia,
    ← ReflectionSystem.signature_eq_inertia] at h
  exact h

/-- **Node addition, characteristic polynomial** at a number `t`:
`det (B' - t) = (2δ - t) det (B - t) - 4 cᵀ adj(B - t) c`. -/
theorem addNode_det_sub_smul_one (t : ℝ) :
    ((Γ.addNode s c hc).toBilinearForm - t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).det =
      (2 * s.toReal - t) * (Γ.toBilinearForm - t • (1 : Matrix (Fin n) (Fin n) ℝ)).det -
        4 * (c ⬝ᵥ ((Γ.toBilinearForm - t • (1 : Matrix (Fin n) (Fin n) ℝ)).adjugate *ᵥ c)) := by
  rw [← det_submatrix_equiv_self (growEquiv n), submatrix_sub, Pi.sub_apply, Pi.sub_apply,
    submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv,
    addNode_toBilinearForm_submatrix, det_border_sub_smul_one, quad_scale]

open Polynomial in
/-- **Node addition, characteristic polynomial**:
`χ_{B'} = (X - 2δ) χ_B - uᵀ adj(X - B) u` with `u = -2c`. -/
theorem addNode_charpoly :
    (Γ.addNode s c hc).toBilinearForm.charpoly =
      (X - C (2 * s.toReal)) * Γ.toBilinearForm.charpoly -
        (fun i => C (-2 * c i)) ⬝ᵥ
          (Γ.toBilinearForm.charmatrix.adjugate *ᵥ fun i => C (-2 * c i)) := by
  rw [← charpoly_border, ← addNode_toBilinearForm_submatrix Γ s c hc]
  exact (charpoly_reindex (growEquiv n).symm _).symm

open Polynomial in
/-- If the new node meets only the old node `i`, with cosine `a`, then
`χ_{B'} = (X - 2δ) χ_B - 4a² χ_{B ∖ i}`. -/
theorem addNode_charpoly_single (i : Fin n) (a : ℝ)
    (ha : ∀ k, -1 ≤ (Pi.single i a : Fin n → ℝ) k ∧ (Pi.single i a : Fin n → ℝ) k ≤ 1) :
    (Γ.addNode s (Pi.single i a) ha).toBilinearForm.charpoly =
      (X - C (2 * s.toReal)) * Γ.toBilinearForm.charpoly -
        C (4 * a ^ 2) * (eraseNode Γ.toBilinearForm i).charpoly := by
  have hu : (fun k => -2 * (Pi.single i a : Fin n → ℝ) k) = Pi.single i (-2 * a) := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have h := charpoly_border_single Γ.toBilinearForm i (-2 * a) (2 * s.toReal)
  rw [← hu, ← addNode_toBilinearForm_submatrix Γ s _ ha] at h
  rw [show 4 * a ^ 2 = (-2 * a) ^ 2 by ring, ← h]
  exact (charpoly_reindex (growEquiv n).symm _).symm

/-- **The secular equation for graphs.** If `t` is not an eigenvalue of `B`, then `t` is an
eigenvalue of `B'` exactly when `2δ - t - ∑ⱼ (u · vⱼ)² / (λⱼ - t) = 0`, `u = -2c`, where
`(λⱼ, vⱼ)` are the eigenpairs of `B`. -/
theorem addNode_eigenvalue_iff_secular (t : ℝ)
    (ht : ∀ j, Γ.toReflectionSystem.B_isHermitian.eigenvalues j ≠ t) :
    (∃ k, (Γ.addNode s c hc).toReflectionSystem.B_isHermitian.eigenvalues k = t) ↔
      secular Γ.toReflectionSystem.B_isHermitian (fun i => -2 * c i) (2 * s.toReal) t = 0 := by
  rw [← eigenvalue_border_iff_secular Γ.toReflectionSystem.B_isHermitian _ _ _ ht,
    exists_eigenvalue_eq_iff, exists_eigenvalue_eq_iff, toReflectionSystem_B,
    toReflectionSystem_B, ← addNode_toBilinearForm_submatrix Γ s c hc,
    ← submatrix_one_equiv (growEquiv n)]
  exact iff_of_eq (congrArg (· = 0) (det_submatrix_equiv_self (growEquiv n)
    ((Γ.addNode s c hc).toBilinearForm - t • 1)).symm)

end addNode

section setEdge

variable (Γ : CosineCoxeterGraph n) {i j : Fin n} (hij : i ≠ j) (c : ℝ) (hc : -1 ≤ c ∧ c ≤ 1)

include hij in
/-- Changing the edge `{i, j}` to cosine `c` adds `-2(c - c_ij)(E_ij + E_ji)` to the form. -/
theorem setEdge_toBilinearForm : (Γ.setEdge i j c hc).toBilinearForm =
    Γ.toBilinearForm + (-2 * (c - Γ.cosine i j)) • edgeUnit i j := by
  ext a b
  have hs := Γ.cosine_symm i j
  simp only [toBilinearForm, setEdge, edgeUnit, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hij, hij.symm]
    ring
  · by_cases h2 : a = j ∧ b = i
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hij, hij.symm, hs]
      ring
    · have h1' : ¬(i = a ∧ j = b) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
      have h2' : ¬(j = a ∧ i = b) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
      simp [h1, h2, h1', h2']

include hij in
/-- **Edge addition, determinant**, for every form, singular or not. With `t = c - c_ij` (so
`t = c` for a new edge),
`det B' = det B - 4t adj(B)_ij - 4t² det B_{∖{i, j}}`. -/
theorem setEdge_det : (Γ.setEdge i j c hc).toBilinearForm.det = Γ.toBilinearForm.det -
    4 * (c - Γ.cosine i j) * Γ.toBilinearForm.adjugate i j -
      4 * (c - Γ.cosine i j) ^ 2 * (erasePair Γ.toBilinearForm i j).det := by
  have hsym : Γ.toBilinearForm.adjugate j i = Γ.toBilinearForm.adjugate i j := by
    have h := adjugate_transpose Γ.toBilinearForm
    rw [Γ.toBilinearForm_symm] at h
    exact congrFun (congrFun h i) j
  rw [Γ.setEdge_toBilinearForm hij, det_add_edgeUnit _ hij, hsym]
  ring

include hij in
/-- **Edge addition, determinant, `2 × 2` form.** If `det B ≠ 0`, then `det B' = det B · det K`
with `K = [[1 - 2ta, -2td], [-2tb, 1 - 2ta]]`, `a = (B⁻¹)_ij`, `b = (B⁻¹)_ii`, `d = (B⁻¹)_jj`
and `t = c - c_ij`. -/
theorem setEdge_det_eq_mul_det (hdet : Γ.toBilinearForm.det ≠ 0) :
    (Γ.setEdge i j c hc).toBilinearForm.det = Γ.toBilinearForm.det *
      !![1 - 2 * (c - Γ.cosine i j) * Γ.toBilinearForm⁻¹ i j,
          -2 * (c - Γ.cosine i j) * Γ.toBilinearForm⁻¹ j j;
        -2 * (c - Γ.cosine i j) * Γ.toBilinearForm⁻¹ i i,
          1 - 2 * (c - Γ.cosine i j) * Γ.toBilinearForm⁻¹ i j].det := by
  rw [Γ.setEdge_toBilinearForm hij, det_add_edgeUnit_eq_mul_det Γ.toBilinearForm_isHermitian hdet,
    det_fin_two_of, det_fin_two_of]
  ring

include hij in
/-- **Edge addition, signature.** If `det B ≠ 0` and the cosine really changes, then
`sig B' + (1, 1, 0) = sig B + In L`, where, with `t = c - c_ij`,
`L = [[-(B⁻¹)_ii, 1/(2t) - (B⁻¹)_ij], [1/(2t) - (B⁻¹)_ij, -(B⁻¹)_jj]]`. -/
theorem setEdge_signature (hdet : Γ.toBilinearForm.det ≠ 0) (ht : c ≠ Γ.cosine i j) :
    (Γ.setEdge i j c hc).toReflectionSystem.signature + (1, 1, 0) =
      Γ.toReflectionSystem.signature +
        inertia !![-Γ.toBilinearForm⁻¹ i i,
            1 / (2 * (c - Γ.cosine i j)) - Γ.toBilinearForm⁻¹ i j;
          1 / (2 * (c - Γ.cosine i j)) - Γ.toBilinearForm⁻¹ i j, -Γ.toBilinearForm⁻¹ j j] := by
  have ht' : c - Γ.cosine i j ≠ 0 := sub_ne_zero.mpr ht
  rw [ReflectionSystem.signature_eq_inertia, ReflectionSystem.signature_eq_inertia,
    toReflectionSystem_B, toReflectionSystem_B, Γ.setEdge_toBilinearForm hij,
    inertia_add_edgeUnit Γ.toBilinearForm_isHermitian hdet i j
      (mul_ne_zero (by norm_num) ht' : -2 * (c - Γ.cosine i j) ≠ 0),
    show -1 / (-2 * (c - Γ.cosine i j)) = 1 / (2 * (c - Γ.cosine i j)) by
      rw [neg_mul, neg_div_neg_eq]]

include hij in
/-- **Edge addition without the hypothesis `det B ≠ 0`**: the numbers of positive and negative
eigenvalues each move by at most one, up or down. -/
theorem setEdge_eigenCount_bounds :
    let S := Γ.toReflectionSystem
    let S' := (Γ.setEdge i j c hc).toReflectionSystem
    (S'.posEigenCount ≤ S.posEigenCount + 1 ∧ S.posEigenCount ≤ S'.posEigenCount + 1) ∧
      (S'.negEigenCount ≤ S.negEigenCount + 1 ∧ S.negEigenCount ≤ S'.negEigenCount + 1) := by
  intro S S'
  have h := inertia_add_edgeUnit_bounds Γ.toBilinearForm i j (-2 * (c - Γ.cosine i j))
  rw [← Γ.setEdge_toBilinearForm hij c hc, ← toReflectionSystem_B, ← toReflectionSystem_B,
    ← ReflectionSystem.signature_eq_inertia, ← ReflectionSystem.signature_eq_inertia] at h
  exact h

end setEdge

/-! ### Every graph is built from one node -/

/-- `Γ` is **built from one node** by adding isolated nodes, one at a time, and edges with
cosines in `C`, one at a time, between nodes that are not yet joined. The two kinds of step may
come in any order. -/
inductive BuiltFrom (C : Set ℝ) : ∀ {n : ℕ}, CosineCoxeterGraph n → Prop
  | single (s : Sign) : BuiltFrom C (singleNode s)
  | node {n : ℕ} {Γ : CosineCoxeterGraph n} (s : Sign) (h : BuiltFrom C Γ) :
      BuiltFrom C (Γ.addNode s (fun _ => 0) fun _ => by norm_num)
  | edge {n : ℕ} {Γ : CosineCoxeterGraph n} (h : BuiltFrom C Γ) (i j : Fin n) (hij : i ≠ j)
      (h0 : Γ.cosine i j = 0) (c : ℝ) (hc : -1 ≤ c ∧ c ≤ 1) (hC : c ∈ C) :
      BuiltFrom C (Γ.setEdge i j c hc)

/-- Attaching a node by a whole star of edges is a node step followed by edge steps. -/
lemma BuiltFrom.addNode {C : Set ℝ} {Γ : CosineCoxeterGraph n} (h : BuiltFrom C Γ) (s : Sign)
    (c : Fin n → ℝ) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (hC : ∀ i, c i = 0 ∨ c i ∈ C) :
    BuiltFrom C (Γ.addNode s c hc) := by
  have key : ∀ S : Finset (Fin n), BuiltFrom C
      (Γ.addNode s (fun i => if i ∈ S then c i else 0) fun i => by
        split_ifs; exacts [hc i, by norm_num]) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using h.node s
    | insert a S ha ih =>
      rcases hC a with h0 | h1
      · convert ih using 3 with i
        by_cases hi : i = a
        · subst hi; simp [h0]
        · simp [hi]
      · have := ih.edge a.castSucc (Fin.last n) (Fin.castSucc_ne_last a) (by simp [ha]) (c a)
          (hc a) h1
        convert this using 1
        refine CosineCoxeterGraph.ext' (fun i => rfl) fun i j => ?_
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [setEdge, (Fin.castSucc_ne_last a).symm]
        · by_cases hj : j = a
          · subst hj; simp [setEdge]
          · simp [setEdge, hj]
        · by_cases hi : i = a
          · subst hi; simp [setEdge]
          · simp [setEdge, hi]
        · simp [setEdge]
  simpa using key Finset.univ

/-- The graph on the first `n` nodes. -/
def deleteLast (Δ : CosineCoxeterGraph (n + 1)) : CosineCoxeterGraph n where
  sign i := Δ.sign i.castSucc
  cosine i j := Δ.cosine i.castSucc j.castSucc
  cosine_symm _ _ := Δ.cosine_symm _ _
  neg_one_le_cosine _ _ := Δ.neg_one_le_cosine _ _
  cosine_le_one _ _ := Δ.cosine_le_one _ _

/-- **Decomposition**: a graph on `n + 1` nodes is the node addition of its last node to the
graph on the first `n`. (`cosine i i` is a value the form never reads; it is `0` here.) -/
theorem eq_deleteLast_addNode (Δ : CosineCoxeterGraph (n + 1))
    (h0 : Δ.cosine (Fin.last n) (Fin.last n) = 0) :
    Δ = Δ.deleteLast.addNode (Δ.sign (Fin.last n)) (fun i => Δ.cosine i.castSucc (Fin.last n))
      fun _ => ⟨Δ.neg_one_le_cosine _ _, Δ.cosine_le_one _ _⟩ := by
  refine CosineCoxeterGraph.ext' (fun i => ?_) fun i j => ?_
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [deleteLast]
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [h0]
    · simp [Δ.cosine_symm]
    · simp
    · simp [deleteLast]

/-- **Construction theorem.** The graphs built from one node with edge cosines in `C` are
exactly the graphs with at least one node, no loops, and every edge cosine in `C`. -/
theorem builtFrom_iff (C : Set ℝ) (Γ : CosineCoxeterGraph n) :
    BuiltFrom C Γ ↔ 0 < n ∧ (∀ i, Γ.cosine i i = 0) ∧
      ∀ i j, i ≠ j → Γ.cosine i j = 0 ∨ Γ.cosine i j ∈ C := by
  constructor
  · intro h
    induction h with
    | single s => exact ⟨one_pos, fun _ => rfl, fun _ _ _ => Or.inl rfl⟩
    | node s _ ih =>
      refine ⟨Nat.succ_pos _, fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [ih.2.1]
      · revert hij
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
        · simp
        · simp
        · simp
        · intro hij
          simpa using ih.2.2 i j fun h => hij (congrArg _ h)
    | edge _ i j hij h0 c hc hC ih =>
      refine ⟨ih.1, fun a => ?_, fun a b hab => ?_⟩
      · have : ¬(a = i ∧ a = j ∨ a = j ∧ a = i) := by
          rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          exacts [hij h, hij h.symm]
        simp only [setEdge, this, ↓reduceIte, ih.2.1]
      · simp only [setEdge]
        split_ifs
        exacts [Or.inr hC, ih.2.2 a b hab]
  · rintro ⟨hn, h0, hC⟩
    induction n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have : Γ = singleNode (Γ.sign 0) := by
          refine CosineCoxeterGraph.ext' (fun i => ?_) fun i j => ?_
          · rw [Fin.fin_one_eq_zero i]; rfl
          · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, h0]; rfl
        rw [this]
        exact .single _
      · rw [Γ.eq_deleteLast_addNode (h0 _)]
        refine (ih Γ.deleteLast hpos (fun i => h0 _) fun i j hij => hC _ _ ?_).addNode _ _ _
          fun i => hC _ _ (Fin.castSucc_ne_last i)
        exact fun h => hij (Fin.castSucc_injective _ h)

/-- Every cosine graph with at least one node has the form, and so the reflection system, of a
graph built from one node. -/
theorem exists_builtFrom (Γ : CosineCoxeterGraph n) (hn : 0 < n) :
    ∃ Δ : CosineCoxeterGraph n, BuiltFrom (Set.Icc (-1) 1) Δ ∧
      Δ.toReflectionSystem = Γ.toReflectionSystem := by
  refine ⟨{ sign := Γ.sign, cosine := fun i j => if i = j then 0 else Γ.cosine i j,
            cosine_symm := fun i j => by rw [Γ.cosine_symm i j]; exact if_congr eq_comm rfl rfl
            neg_one_le_cosine := fun i j => by
              split_ifs; exacts [by norm_num, Γ.neg_one_le_cosine i j]
            cosine_le_one := fun i j => by
              split_ifs; exacts [by norm_num, Γ.cosine_le_one i j] }, ?_, ?_⟩
  · refine (builtFrom_iff _ _).mpr ⟨hn, fun i => by simp, fun i j hij => Or.inr ?_⟩
    simp [hij, Γ.neg_one_le_cosine, Γ.cosine_le_one]
  · refine toReflectionSystem_eq_of_form ?_
    ext i j
    by_cases hij : i = j <;> simp [toBilinearForm, hij]

/-- **Every simply-laced graph is built from one node** by adding nodes and edges of cosine
`1/2` (label `3`), and nothing else arises that way: a reflection system on `n ≥ 1` nodes comes
from such a construction exactly when it is that of a `simplyLacedGraph`. -/
theorem simplyLaced_iff_builtFrom (S : ReflectionSystem n) (hn : 0 < n) :
    (∃ sign adj hadj, S = (simplyLacedGraph sign adj hadj).toReflectionSystem) ↔
      ∃ Δ : CosineCoxeterGraph n, BuiltFrom {1 / 2} Δ ∧ S = Δ.toReflectionSystem := by
  have hform : ∀ (Δ : CosineCoxeterGraph n) (adj : Fin n → Fin n → Bool) (hadj),
      (∀ i j, i ≠ j → Δ.cosine i j = if adj i j then 1 / 2 else 0) →
      (simplyLacedGraph Δ.sign adj hadj).toReflectionSystem = Δ.toReflectionSystem := by
    intro Δ adj hadj h
    rw [← MixedSignCoxeterGraph.toCosineGraph_toReflectionSystem]
    refine toReflectionSystem_eq_of_form ?_
    rw [MixedSignCoxeterGraph.toCosineGraph_toBilinearForm]
    ext i j
    rw [simplyLacedGraph_bilinearForm_apply]
    by_cases hij : i = j
    · simp [toBilinearForm, hij]
    · simp only [toBilinearForm, Matrix.of_apply, hij, ↓reduceIte, h i j hij]
      split_ifs <;> norm_num
  constructor
  · rintro ⟨sign, adj, hadj, rfl⟩
    let Δ : CosineCoxeterGraph n :=
      { sign := sign
        cosine := fun i j => if i ≠ j ∧ adj i j then 1 / 2 else 0
        cosine_symm := fun i j => by
          rw [hadj i j]; exact if_congr (and_congr_left' ne_comm) rfl rfl
        neg_one_le_cosine := fun i j => by split_ifs <;> norm_num
        cosine_le_one := fun i j => by split_ifs <;> norm_num }
    refine ⟨Δ, (builtFrom_iff _ _).mpr ⟨hn, fun i => by simp [Δ], fun i j _ => ?_⟩,
      hform Δ adj hadj fun i j hij => by simp [Δ, hij]⟩
    simp only [Δ]
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  · rintro ⟨Δ, hΔ, rfl⟩
    refine ⟨Δ.sign, fun i j => decide (Δ.cosine i j ≠ 0),
      fun i j => by simp only [Δ.cosine_symm i j], (hform Δ _ _ fun i j hij => ?_).symm⟩
    rcases ((builtFrom_iff _ _).mp hΔ).2.2 i j hij with h | h
    · simp [h]
    · rw [Set.mem_singleton_iff] at h
      simp [h]

/-! ### Paths and cycles as special cases -/

section PathCycle

/-- A path is grown by attaching its last node to the end of the shorter path. -/
theorem path_succ (sign : Fin (n + 2) → Sign) (c : ℕ → ℝ) (hc : ∀ k, -1 ≤ c k ∧ c k ≤ 1) :
    path sign c hc = (path (fun i => sign i.castSucc) c hc).addNode (sign (Fin.last _))
      (Pi.single (Fin.last n) (c n)) fun i => by
        by_cases hi : i = Fin.last n
        · subst hi; simpa using hc n
        · simp [hi] := by
  refine CosineCoxeterGraph.ext' (fun i => ?_) fun i j => ?_
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [path]
  · have hval : ∀ i : Fin (n + 1), (Pi.single (Fin.last n) (c n) : Fin (n + 1) → ℝ) i =
        if n + 1 = i.val + 1 then c i.val else 0 := by
      intro i
      by_cases hi : i = Fin.last n
      · subst hi; simp
      · have : ¬ n = i.val := fun h => hi (Fin.ext h.symm)
        simp [hi, this]
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [path]
    · have := j.2
      rw [addNode_cosine_last', hval]
      simp only [path, Fin.val_last, Fin.val_castSucc]
      rw [ite_eq_right (by omega)]
    · have := i.2
      rw [addNode_cosine_last, hval]
      simp only [path, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
    · simp [path]

/-- **The path recursion from node addition**: `det P_{n+2} = 2δ det P_{n+1} - 4c² det P_n`,
with `δ` the sign of the last node and `c` the cosine of the last edge. -/
theorem path_det_succ_succ (sign : Fin (n + 2) → Sign) (c : ℕ → ℝ)
    (hc : ∀ k, -1 ≤ c k ∧ c k ≤ 1) :
    (path sign c hc).toBilinearForm.det =
      2 * (sign (Fin.last _)).toReal *
        (path (fun i => sign i.castSucc) c hc).toBilinearForm.det -
      4 * c n ^ 2 * (path (fun i : Fin n => sign i.castSucc.castSucc) c hc).toBilinearForm.det := by
  rw [path_succ, addNode_det, single_dotProduct, mulVec_single]
  have h : (path (fun i : Fin (n + 1) => sign i.castSucc) c hc).toBilinearForm.adjugate
      (Fin.last n) (Fin.last n) =
      (path (fun i : Fin n => sign i.castSucc.castSucc) c hc).toBilinearForm.det := by
    rw [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1
    ext i j
    simp [toBilinearForm, path]
  simp [h]
  ring

/-- **The path signature step** (the rank-4 automaton in any rank): if the shorter path is
nondegenerate, the last node adds the sign of `2δ - 4c² det P_n / det P_{n+1}`. -/
theorem path_signature_succ_succ (sign : Fin (n + 2) → Sign) (c : ℕ → ℝ)
    (hc : ∀ k, -1 ≤ c k ∧ c k ≤ 1)
    (hdet : (path (fun i => sign i.castSucc) c hc).toBilinearForm.det ≠ 0) :
    (path sign c hc).toReflectionSystem.signature =
      (path (fun i => sign i.castSucc) c hc).toReflectionSystem.signature +
        signInertia (2 * (sign (Fin.last _)).toReal - 4 * c n ^ 2 *
          (path (fun i : Fin n => sign i.castSucc.castSucc) c hc).toBilinearForm.det /
            (path (fun i => sign i.castSucc) c hc).toBilinearForm.det) := by
  have h1 := path_det_succ_succ sign c hc
  rw [path_succ] at h1 ⊢
  rw [addNode_det_eq_mul_newPivot _ _ _ _ hdet] at h1
  rw [addNode_signature _ _ _ _ hdet]
  congr 2
  field_simp
  linear_combination h1

/-- The cycle on `m + 3` nodes: the path closed by an edge of cosine `d` between its ends. -/
noncomputable def cycle {m : ℕ} (sign : Fin (m + 3) → Sign) (c : ℕ → ℝ)
    (hc : ∀ k, -1 ≤ c k ∧ c k ≤ 1) (d : ℝ) (hd : -1 ≤ d ∧ d ≤ 1) : CosineCoxeterGraph (m + 3) :=
  (path sign c hc).setEdge 0 (Fin.last _) d hd

/-- The corner cofactor of a path is the product of its edges: `adj(P)_{0, last} = ∏ 2c_k`. -/
lemma path_adjugate_corner (sign : Fin (n + 1) → Sign) (c : ℕ → ℝ)
    (hc : ∀ k, -1 ≤ c k ∧ c k ≤ 1) :
    (path sign c hc).toBilinearForm.adjugate 0 (Fin.last n) = ∏ k : Fin n, 2 * c k := by
  rw [adjugate_fin_succ_eq_det_submatrix, det_of_isLowerTriangular]
  · have h : ∀ k : Fin n, (path sign c hc).toBilinearForm.submatrix (Fin.last n).succAbove
        (Fin.succAbove 0) k k = -1 * (2 * c k) := by
      intro k
      have hk : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
      simp [toBilinearForm, path, hk]
    simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fin.val_last, Fin.val_zero, add_zero, ← mul_assoc, ← mul_pow]
    norm_num
  · intro i j hij
    have hij' : i.val < j.val := hij
    have h1 : i.castSucc ≠ j.succ := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    have h2 : ¬ j.val = i.val := by omega
    have h3 : ¬ i.val = j.val + 1 + 1 := by omega
    simp [toBilinearForm, path, h1, h2, h3]

/-- **The cycle determinant from edge addition**, any signs, any cosines, any length `m + 3`:
`det C = det P - 4d ∏ 2c_k - 4d² det P'`, where `P` is the path obtained by deleting the
closing edge (cosine `d`) and `P'` the path obtained by deleting both of its ends. -/
theorem cycle_det {m : ℕ} (sign : Fin (m + 3) → Sign) (c : ℕ → ℝ)
    (hc : ∀ k, -1 ≤ c k ∧ c k ≤ 1) (d : ℝ) (hd : -1 ≤ d ∧ d ≤ 1) :
    (cycle sign c hc d hd).toBilinearForm.det = (path sign c hc).toBilinearForm.det -
      4 * d * ∏ k : Fin (m + 2), 2 * c k -
      4 * d ^ 2 * (path (fun i : Fin (m + 1) => sign i.succ.castSucc) (fun k => c (k + 1))
        fun k => hc (k + 1)).toBilinearForm.det := by
  have h0 : (path sign c hc).cosine 0 (Fin.last (m + 2)) = 0 := by simp [path]
  have hne : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := (Fin.last_pos).ne
  rw [cycle, setEdge_det _ hne, h0, sub_zero, path_adjugate_corner]
  congr 2
  let e : Fin (m + 1) ≃ {k : Fin (m + 3) // ¬(k = 0 ∨ k = Fin.last (m + 2))} :=
    { toFun := fun k => ⟨k.succ.castSucc, by
        have := k.2
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]
        omega⟩
      invFun := fun k => ⟨k.1.val - 1, by
        have h := k.2
        have := k.1.2
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at h
        omega⟩
      left_inv := fun k => by ext; simp
      right_inv := fun k => by
        have h := k.2
        simp only [Fin.ext_iff, Fin.val_zero] at h
        ext
        simp
        omega }
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp [erasePair, e, toBilinearForm, path, Fin.ext_iff]

/-- The 4-cycle of `SignBlocks.lean` is the general cycle, so `cycle4_det` is a case of
`cycle_det`. -/
theorem cycle4_eq_cycle (sign : Fin 4 → Sign) (a b c d : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1) :
    cycle4 sign a b c d ha hb hc hd =
      cycle sign (fun k => if k = 0 then a else if k = 1 then b else c)
        (fun k => by split_ifs <;> assumption) d hd := by
  refine CosineCoxeterGraph.ext' (fun _ => rfl) fun i j => ?_
  change (cycle4 sign a b c d ha hb hc hd).cosine i j =
    if i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 then d else
      if j.val = i.val + 1 then (if i.val = 0 then a else if i.val = 1 then b else c)
      else if i.val = j.val + 1 then (if j.val = 0 then a else if j.val = 1 then b else c) else 0
  fin_cases i <;> fin_cases j <;> simp [cycle4]

end PathCycle

end CosineCoxeterGraph

end MixedSignCoxeter
