/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibDraft.Howlett
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The product formula behind Howlett's theorem

For any square matrix `A` over a commutative ring, with `N` its strictly upper part,
`(1 - e₀ A₀) (1 - e₁ A₁) ⋯ = (1 + N)⁻¹ (1 + N - A)`, where `Aᵢ` is row `i`.

The formula is **known**: S. Ladkani, *On the periodicity of Coxeter transformations and the
non-negativity of their Euler forms* (arXiv:math/0611201), Theorem 2.9 and Remark 2.10, states it
for integer matrices. P. Boalch (arXiv:math/0308221), Theorem 2, gives the version for
pseudo-reflections and credits Killing and Coxeter. Stephanie Alexander proved it in Lean
independently: `CoxElt.lean` in github.com/stalex444/stalex444-star-tree-coxeter-ladders.

## Main results

* `exists_prod_rankOne`: a product of `L` rank-one changes `1 - x_a y_a` is `1 - X Z`, where
  `(1 + N) Z = Y` and `N` is the strictly upper part of `Y X`.
* `one_add_upper_mul_prod`: the product formula for any square matrix. Multiplying `1 + N` by the
  factors one at a time turns its rows, from the top, into those of `1 + N - A`.
* `triangular_mul_prod`: for an upper triangular `U` with nonzero diagonal and any `c`, the
  product of the maps `1 - (U a a)⁻¹ e_a (U + c Uᵀ)_a` is `-c U⁻¹ Uᵀ`. `c = 1` gives reflections
  and `c = -1` gives twists (`triangular_mul_prod_twist`).
* `howlett_of_product_formula`: Theorem 1.1 of the dissertation, from `triangular_mul_prod`.
* `charpoly_word`: letters of a word may repeat. The matrix with one row per letter has the
  characteristic polynomial of the product, up to powers of `X - 1`.
* `pennerForm_mul_prod`: for letters with signs `±1` and crossings only between opposite signs,
  the product of Penner's matrices `1 + e_a S_a` **equals** `U⁻¹ Uᵀ`.
* `charpoly_penner_word`: the last two together, for a word in curves that may repeat.
* `rotation_mul_pow`: the `m`-th power of `ρ P` is a word in rotated copies of `P`, times `ρ ^ m`.
-/

open Matrix Polynomial

namespace MixedSignCoxeter

namespace ProductFormula

variable {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]

/-- The strictly upper part of a square matrix. -/
def upper {L : ℕ} (A : Matrix (Fin L) (Fin L) R) : Matrix (Fin L) (Fin L) R :=
  of fun a b => if a < b then A a b else 0

/-- The rank-one change `1 - x_a y_a`, for column `a` of `X` and row `a` of `Y`. -/
def rankOne {L : ℕ} (X : Matrix m (Fin L) R) (Y : Matrix (Fin L) m R) (a : Fin L) : Matrix m m R :=
  1 - vecMulVec (fun i => X i a) (Y a)

/-- **Product of rank-one changes.** -/
theorem exists_prod_rankOne : ∀ {L : ℕ} (X : Matrix m (Fin L) R) (Y : Matrix (Fin L) m R),
    ∃ Z : Matrix (Fin L) m R, (1 + upper (Y * X)) * Z = Y ∧
      (List.ofFn (rankOne X Y)).prod = 1 - X * Z
  | 0, X, Y => ⟨Y, Subsingleton.elim _ _, by ext i j; simp⟩
  | L + 1, X, Y => by
    obtain ⟨Z, hZ, hP⟩ := exists_prod_rankOne (X.submatrix id Fin.succ) (Y.submatrix Fin.succ id)
    set P := (1 : Matrix m m R) - X.submatrix id Fin.succ * Z with hPdef
    obtain ⟨W, hW0, hWs⟩ : ∃ W : Matrix (Fin (L + 1)) m R,
        (∀ j, W 0 j = (Y 0 ᵥ* P) j) ∧ ∀ (a : Fin L) (j : m), W a.succ j = Z a j :=
      ⟨of fun a j => Fin.cases ((Y 0 ᵥ* P) j) (fun b => Z b j) a, fun _ => rfl, fun _ _ => rfl⟩
    refine ⟨W, ?_, ?_⟩
    · ext a j
      refine Fin.cases ?_ (fun a => ?_) a
      · have h : ((Y 0 ᵥ* (X.submatrix id Fin.succ * Z)) j) =
            ∑ b : Fin L, (Y * X) 0 b.succ * Z b j := by
          rw [← Matrix.vecMul_vecMul]
          simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [upper, of_apply, lt_self_iff_false, ite_false, zero_mul, zero_add, Fin.succ_pos,
          ite_true, hW0, hWs]
        rw [← h, hPdef, Matrix.vecMul_sub, Matrix.vecMul_one]
        simp
      · have h := congrFun (congrFun hZ a) j
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply] at h ⊢
        rw [Fin.sum_univ_succ]
        simpa [upper, Matrix.mul_apply, hWs] using h
    · have hrec : (List.ofFn fun a : Fin L => rankOne X Y a.succ).prod = P := hP
      rw [List.ofFn_succ, List.prod_cons, hrec]
      ext i j
      rw [rankOne, Matrix.sub_mul, Matrix.one_mul, Matrix.vecMulVec_mul]
      have hPij : P i j = (1 : Matrix m m R) i j - ∑ b : Fin L, X i b.succ * Z b j := by
        simp [hPdef, Matrix.mul_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, vecMulVec_apply, hW0, hWs,
        hPij]
      ring

/-- The factor `1 - e_k A_k`: the identity matrix with row `k` of `A` subtracted from row `k`. -/
def factor {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : Matrix (Fin n) (Fin n) R :=
  1 - vecMulVec (Pi.single k 1) (A k)

/-- After `k` factors: the first `k` rows are those of `1 + N - A`, the rest those of `1 + N`. -/
def mixed {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j => if (i : ℕ) < k then (1 + upper A - A) i j else (1 + upper A) i j

/-- Column `k` of `mixed A k` is the basis vector `e_k`. -/
lemma mixed_mulVec_single {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    mixed A k *ᵥ Pi.single k 1 = Pi.single k 1 := by
  ext i
  rw [mulVec_single_one, col_apply]
  rcases lt_trichotomy i k with h | rfl | h
  · simp [mixed, upper, h, h.ne]
  · simp [mixed, upper]
  · simp [mixed, upper, h.not_gt, h.ne']

/-- Each factor changes one more row. -/
lemma mixed_mul_factor {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    mixed A k * factor A k = mixed A (k + 1) := by
  rw [factor, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, mixed_mulVec_single]
  ext i j
  rcases lt_trichotomy i k with h | rfl | h
  · simp [mixed, vecMulVec_apply, h, h.ne, h.le]
  · simp [mixed, vecMulVec_apply]
  · simp [mixed, vecMulVec_apply, h.not_gt, h.ne', h.not_ge]

/-- **The product formula** for any square matrix: `(1 + N) P = 1 + N - A`. -/
theorem one_add_upper_mul_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (1 + upper A) * (List.ofFn (factor A)).prod = 1 + upper A - A := by
  have step : ∀ k ≤ n, (1 + upper A) * ((List.ofFn (factor A)).take k).prod = mixed A k := by
    intro k
    induction k with
    | zero => intro _; ext i j; simp [mixed]
    | succ k ih =>
      intro hk
      rw [List.take_add_one, List.prod_append, ← Matrix.mul_assoc, ih (by omega)]
      simpa [List.getElem?_ofFn, Nat.lt_of_succ_le hk] using mixed_mul_factor A ⟨k, hk⟩
  have h := step n le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  ext i j
  simp [mixed]

/-- `1 + N` has determinant `1`, so the formula determines the product. -/
theorem det_one_add_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : (1 + upper A).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [upper]
  · intro i j hij
    have hij' : j < i := hij
    simp [upper, not_lt_of_gt hij', ne_of_gt hij']

/-- The product formula, solved for the product. -/
theorem prod_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (List.ofFn (factor A)).prod = (1 + upper A)⁻¹ * (1 + upper A - A) := by
  have h : IsUnit (1 + upper A).det := by rw [det_one_add_upper]; exact isUnit_one
  rw [← one_add_upper_mul_prod A, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.one_mul]

/-! ## Triangular forms: reflections and twists -/

section Triangular

variable {K : Type*} [Field K] {n : ℕ}

/-- The map attached to node `a`: a reflection for `c = 1`, a twist for `c = -1`. -/
def node (U : Matrix (Fin n) (Fin n) K) (c : K) (a : Fin n) : Matrix (Fin n) (Fin n) K :=
  1 - vecMulVec (Pi.single a 1) ((U a a)⁻¹ • (U + c • Uᵀ) a)

/-- For an upper triangular `U` with nonzero diagonal, `U P = -c Uᵀ`. -/
theorem triangular_mul_prod (U : Matrix (Fin n) (Fin n) K) (c : K)
    (hU : ∀ i j, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0) :
    U * (List.ofFn (node U c)).prod = -(c • Uᵀ) := by
  set A : Matrix (Fin n) (Fin n) K := diagonal (fun i => (U i i)⁻¹) * (U + c • Uᵀ) with hA
  have hrow : ∀ i, A i = (U i i)⁻¹ • (U + c • Uᵀ) i := by
    intro i; ext j; simp [hA, Matrix.diagonal_mul]
  have h1 : 1 + upper A = diagonal (fun i => (U i i)⁻¹) * U := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [upper, h, hA, Matrix.diagonal_mul, ne_of_lt h, hU j i h]
    · simp [upper, Matrix.diagonal_mul, hd]
    · simp [upper, not_lt_of_gt h, ne_of_gt h, Matrix.diagonal_mul, hU i j h]
  have hD : diagonal (fun i => U i i) * diagonal (fun i => (U i i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hd i)
  have hf : node U c = factor A := by
    funext i; rw [node, factor, hrow]
  have h := congrArg (diagonal (fun i => U i i) * ·) (one_add_upper_mul_prod A)
  beta_reduce at h
  rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD, Matrix.one_mul, hA, ← Matrix.mul_sub,
    ← Matrix.mul_assoc, hD, Matrix.one_mul] at h
  rw [hf, h]
  abel

/-- The twist product is `U⁻¹ Uᵀ`, written without the inverse. -/
theorem triangular_mul_prod_twist (U : Matrix (Fin n) (Fin n) K)
    (hU : ∀ i j, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0) :
    U * (List.ofFn (node U (-1))).prod = Uᵀ := by
  rw [triangular_mul_prod U (-1) hU hd]; simp

/-- With `U + Uᵀ = B`, the node maps for `c = 1` are the reflections of `B`. -/
theorem node_howlettU [NeZero (2 : K)] (S : ReflectionSystem (Fin n) K) (i : Fin n) :
    node (ReflectionSystem.howlettU S.B) 1 i = ReflectionSystem.reflectionMatrix S.B i := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hB := S.B_diag_ne_zero i
  rw [node, one_smul, ReflectionSystem.howlettU_add_transpose]
  ext r c
  by_cases h : r = i
  · subst h
    simp [Matrix.one_apply, vecMulVec_apply]
    field_simp
  · simp [Matrix.one_apply, vecMulVec_apply, h]

/-- **Theorem 1.1 of the dissertation** as a special case of the product formula. -/
theorem howlett_of_product_formula [NeZero (2 : K)] (S : ReflectionSystem (Fin n) K) :
    ReflectionSystem.howlettU S.B * (List.ofFn (ReflectionSystem.reflectionMatrix S.B)).prod =
      -(ReflectionSystem.howlettU S.B)ᵀ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h := triangular_mul_prod (ReflectionSystem.howlettU S.B) 1
    (fun i j hij => by simp [not_lt_of_gt hij, ne_of_gt hij])
    (fun i => by simpa using ⟨S.B_diag_ne_zero i, h2⟩)
  rw [one_smul, funext (node_howlettU S)] at h
  exact h

end Triangular

/-! ## Words with repeated letters -/

/-- `s ^ L det (s + X Z) = s ^ m det (s + Z X)`. -/
theorem pow_mul_det_add_comm {L : ℕ} (s : R) (X : Matrix m (Fin L) R) (Z : Matrix (Fin L) m R) :
    s ^ L * (scalar m s + X * Z).det = s ^ Fintype.card m * (scalar (Fin L) s + Z * X).det := by
  have h := congrArg (Polynomial.eval s) (Matrix.charpoly_mul_comm' (-X) Z)
  simpa [Matrix.eval_charpoly, sub_neg_eq_add] using h

/-- `det (X - (1 - Q)) = det ((X - 1) + Q)`. -/
theorem charpoly_one_sub {k : Type*} [Fintype k] [DecidableEq k] (Q : Matrix k k R) :
    (1 - Q).charpoly = (scalar k (Polynomial.X - 1 : R[X]) + Q.map Polynomial.C).det := by
  rw [Matrix.charpoly]
  congr 1
  ext1 i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.charmatrix_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one,
      Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.map_apply]
    ring
  · simp [h]

/-- **Repeated letters.** For a word of `L` rank-one changes, let `M` be the `L × L` matrix with
`(1 + N) M = 1 + N - Y X`. Then `M` and the product have the same characteristic polynomial up to
powers of `X - 1`: a repeated letter only adds eigenvalues `1`. -/
theorem charpoly_word {L : ℕ} (X : Matrix m (Fin L) R) (Y : Matrix (Fin L) m R)
    (M : Matrix (Fin L) (Fin L) R) (hM : (1 + upper (Y * X)) * M = 1 + upper (Y * X) - Y * X) :
    (Polynomial.X - 1) ^ L * ((List.ofFn (rankOne X Y)).prod).charpoly =
      (Polynomial.X - 1) ^ Fintype.card m * M.charpoly := by
  obtain ⟨Z, hZ, hP⟩ := exists_prod_rankOne X Y
  have hdet : IsUnit (1 + upper (Y * X)).det := by rw [det_one_add_upper]; exact isUnit_one
  have hMZ : M = 1 - Z * X := by
    have h : (1 + upper (Y * X)) * M = (1 + upper (Y * X)) * (1 - Z * X) := by
      rw [hM, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hZ]
    have h' := congrArg ((1 + upper (Y * X))⁻¹ * ·) h
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet] using h'
  rw [hP, hMZ, charpoly_one_sub, charpoly_one_sub, Matrix.map_mul, Matrix.map_mul]
  exact pow_mul_det_add_comm _ _ _

/-! ## Penner's nonnegative matrices -/

section Penner

variable {K : Type*} [Field K] {L : ℕ}

/-- The triangular form of a word with signs `e` and unsigned crossing numbers `S`. -/
def pennerForm (e : Fin L → K) (S : Matrix (Fin L) (Fin L) K) : Matrix (Fin L) (Fin L) K :=
  of fun a b => if a = b then e a else if a < b then -(e a * S a b) else 0

theorem pennerForm_apply (e : Fin L → K) (S : Matrix (Fin L) (Fin L) K) (a b : Fin L) :
    pennerForm e S a b = if a = b then e a else if a < b then -(e a * S a b) else 0 := rfl

/-- If crossings occur only between letters of opposite sign, the product of Penner's matrices
`1 + e_a S_a` is exactly `U⁻¹ Uᵀ` for `U = pennerForm e S`. -/
theorem pennerForm_mul_prod [NeZero (2 : K)] (e : Fin L → K) (S : Matrix (Fin L) (Fin L) K)
    (he : ∀ a, e a * e a = 1) (hS : S.IsSymm) (hopp : ∀ a b, S a b ≠ 0 → e a * e b = -1) :
    pennerForm e S * (List.ofFn fun a => 1 + vecMulVec (Pi.single a 1) (S a)).prod =
      (pennerForm e S)ᵀ := by
  have he0 : ∀ a, e a ≠ 0 := fun a h => by simpa [h] using he a
  have hinv : ∀ a, (e a)⁻¹ = e a := fun a => inv_eq_of_mul_eq_one_left (he a)
  have hdiag : ∀ a, S a a = 0 := by
    intro a
    by_contra h
    have h1 := hopp a a h
    rw [he a] at h1
    exact NeZero.ne (2 : K) (by linear_combination h1)
  have hnode : node (pennerForm e S) (-1) = fun a => 1 + vecMulVec (Pi.single a 1) (S a) := by
    funext a
    rw [node, sub_eq_add_neg, ← Matrix.vecMulVec_neg]
    congr 2
    ext b
    simp only [Pi.neg_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, transpose_apply,
      pennerForm_apply, smul_eq_mul, hinv, ite_true]
    rcases lt_trichotomy a b with h | rfl | h
    · simp only [h, ne_of_lt h, ne_of_gt h, not_lt_of_gt h, ite_true, ite_false]
      linear_combination S a b * he a
    · simp [hdiag]
    · have hs : S b a = S a b := hS.apply a b
      simp only [h, ne_of_lt h, ne_of_gt h, not_lt_of_gt h, ite_true, ite_false, hs]
      by_cases h0 : S a b = 0
      · simp [h0]
      · linear_combination (-(S a b)) * hopp a b h0
  rw [← hnode]
  exact triangular_mul_prod_twist _ (fun i j hij => by
    simp [pennerForm, ne_of_gt hij, not_lt_of_gt hij]) (fun i => by simpa [pennerForm] using he0 i)

/-- **Penner's matrix for a word whose curves may repeat.** Let `w` be a word in `n` curves, `S` the
unsigned crossing numbers of the curves, and `e a` the sign of letter `a`. The product of Penner's
matrices `1 + e_{w a} S_{w a}` has the characteristic polynomial of the twist product `M` of the
triangular form of the letters (`U M = Uᵀ`), up to powers of `X - 1`. -/
theorem charpoly_penner_word [NeZero (2 : K)] {n : ℕ} (w : Fin L → Fin n) (e : Fin L → K)
    (S : Matrix (Fin n) (Fin n) K) (he : ∀ a, e a * e a = 1) (hS : S.IsSymm)
    (hopp : ∀ a b, S (w a) (w b) ≠ 0 → e a * e b = -1) (M : Matrix (Fin L) (Fin L) K)
    (hM : pennerForm e (S.submatrix w w) * M = (pennerForm e (S.submatrix w w))ᵀ) :
    (Polynomial.X - 1) ^ L *
        ((List.ofFn fun a => 1 + vecMulVec (Pi.single (w a) 1) (S (w a))).prod).charpoly =
      (Polynomial.X - 1) ^ n * M.charpoly := by
  set T := S.submatrix w w with hT
  have hTs : T.IsSymm := by ext a b; exact hS.apply _ _
  have hprod := pennerForm_mul_prod e T he hTs hopp
  have hunit : IsUnit (pennerForm e T).det := by
    have htri : (pennerForm e T).IsUpperTriangular := by
      intro i j hij
      have hij' : j < i := hij
      simp [pennerForm_apply, ne_of_gt hij', not_lt_of_gt hij']
    rw [Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro a _ h
    have := he a
    simp only [pennerForm, of_apply, ite_true] at h
    simp [h] at this
  have hMeq : M = (List.ofFn fun a => 1 + vecMulVec (Pi.single a 1) (T a)).prod := by
    have h' := congrArg ((pennerForm e T)⁻¹ * ·) (hM.trans hprod.symm)
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit] using h'
  let X : Matrix (Fin n) (Fin L) K := of fun i a => if i = w a then 1 else 0
  let Y : Matrix (Fin L) (Fin n) K := of fun a j => -S (w a) j
  have hYX : Y * X = -T := by
    ext a b
    simp [X, Y, T, Matrix.mul_apply]
  have hfac : (fun a => 1 + vecMulVec (Pi.single (w a) 1) (S (w a))) = rankOne X Y := by
    funext a
    ext i j
    simp [rankOne, X, Y, vecMulVec_apply, Pi.single_apply]
  have hone := one_add_upper_mul_prod (-T)
  have hfac' : factor (-T) =
      fun a => 1 + vecMulVec (Pi.single a 1) (T a) := by
    funext a
    ext i j
    simp [factor, vecMulVec_apply]
  rw [hfac', ← hMeq, ← hYX] at hone
  have h := charpoly_word X Y M hone
  rwa [← hfac, Fintype.card_fin] at h

/-- **Valdivia's rotation.** The `m`-th power of `ρ P` is the product of the rotated copies
`ρ ^ (k + 1) P ρ ^ -(k + 1)`, times `ρ ^ m`. When `ρ ^ m = 1` the rotation drops out. -/
theorem rotation_mul_pow {G : Type*} [Group G] (ρ P : G) (m : ℕ) :
    (ρ * P) ^ m = (List.ofFn fun k : Fin m => ρ ^ (k + 1 : ℕ) * P * (ρ ^ (k + 1 : ℕ))⁻¹).prod *
      ρ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, List.ofFn_succ', List.concat_eq_append, List.prod_append]
    simp [mul_assoc, pow_succ]

end Penner

end ProductFormula

end MixedSignCoxeter
