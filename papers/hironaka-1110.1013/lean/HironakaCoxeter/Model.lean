/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixedSignCoxeter
public import MathlibDraft.ProductFormula

@[expose] public section

/-!
# The matrices of a mixed-sign Coxeter graph (arXiv:1110.1013, Sections 2.1 and 2.2)

A `SignedGraph n` is a simple graph on `Fin n`, whose order is the order of the vertices, with a
sign at each vertex. Matrices act on columns: column `j` is the image of the vertex `v_j`.

* `U` is `I_s - A⁺`, and `coxeterSystem` is the reflection system of `B = U + Uᵀ` (the
  dissertation's `ReflectionSystem`, so its theorems apply).
* `artin i` is `ρ(σ_i)`, and `artinElement` is `ρ(σ_1^{s(1)} ⋯ σ_n^{s(n)})`.
* `fMap c i` is `f_i^{(c)}`.
-/

open Matrix

namespace HironakaCoxeter

/-- A simply-laced Coxeter graph on ordered vertices with signs. -/
structure SignedGraph (n : ℕ) where
  graph : SimpleGraph (Fin n)
  sign : Fin n → ℤˣ

namespace SignedGraph

variable {n : ℕ} (Γ : SignedGraph n) (K : Type*) [Field K]

/-- The sign of a vertex as a number. -/
def s (i : Fin n) : K := ((Γ.sign i : ℤ) : K)

lemma s_mul_self (i : Fin n) : Γ.s K i * Γ.s K i = 1 := by
  rcases Int.units_eq_one_or (Γ.sign i) with h | h <;> simp [s, h]

lemma s_ne_zero (i : Fin n) : Γ.s K i ≠ 0 := fun h => by simpa [h] using Γ.s_mul_self K i

lemma s_inv (i : Fin n) : (Γ.s K i)⁻¹ = Γ.s K i := inv_eq_of_mul_eq_one_left (Γ.s_mul_self K i)

open scoped Classical in
/-- The entries of the adjacency matrix. -/
noncomputable def a (i j : Fin n) : K := if Γ.graph.Adj i j then 1 else 0

lemma a_comm (i j : Fin n) : Γ.a K i j = Γ.a K j i := by
  by_cases h : Γ.graph.Adj i j
  · simp [a, h, h.symm]
  · have h' : ¬Γ.graph.Adj j i := fun h' => h h'.symm
    simp [a, h, h']

lemma a_self (i : Fin n) : Γ.a K i i = 0 := by simp [a]

/-- `U = I_s - A⁺` (p. 8). -/
noncomputable def U : Matrix (Fin n) (Fin n) K :=
  of fun i j => if i = j then Γ.s K i else if i < j then -Γ.a K i j else 0

lemma U_apply (i j : Fin n) :
    Γ.U K i j = if i = j then Γ.s K i else if i < j then -Γ.a K i j else 0 := rfl

lemma U_lower {i j : Fin n} (h : j < i) : Γ.U K i j = 0 := by
  simp [U_apply, ne_of_gt h, not_lt_of_gt h]

lemma U_diag (i : Fin n) : Γ.U K i i = Γ.s K i := by simp [U_apply]

/-- `B_c = U + c Uᵀ` (p. 10). `B_1` is the symmetric form and `B_{-1}` the skew one. -/
noncomputable def B (c : K) : Matrix (Fin n) (Fin n) K := Γ.U K + c • (Γ.U K)ᵀ

/-- `f_i^{(c)}(v_j) = v_j - s(i) B_c(i, j) v_i` (p. 10). -/
noncomputable def fMap (c : K) (i : Fin n) : Matrix (Fin n) (Fin n) K :=
  of fun r j => (if r = j then 1 else 0) - if r = i then Γ.s K i * Γ.B K c i j else 0

lemma fMap_eq_node (c : K) : Γ.fMap K c = MixedSignCoxeter.ProductFormula.node (Γ.U K) c := by
  funext i
  ext r j
  by_cases h : r = i
  · subst h
    simp [fMap, B, MixedSignCoxeter.ProductFormula.node, Matrix.one_apply, vecMulVec_apply,
      U_diag, s_inv]
  · simp [fMap, MixedSignCoxeter.ProductFormula.node, Matrix.one_apply, vecMulVec_apply, h]

/-- The skew form `F = A⁺ - A⁻` (p. 9). -/
noncomputable def F : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if i < j then Γ.a ℝ i j else if j < i then -Γ.a ℝ i j else 0

lemma F_self (i : Fin n) : Γ.F i i = 0 := by simp [F]

/-- `1 + t e_i F_i`, whose column `j` is `v_j + t F(v_i, v_j) v_i`. -/
noncomputable def shear (t : ℝ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  1 + vecMulVec (Pi.single i 1) (fun j => t * Γ.F i j)

lemma shear_mul (t u : ℝ) (i : Fin n) : Γ.shear t i * Γ.shear u i = Γ.shear (t + u) i := by
  have h : vecMulVec (Pi.single i 1) (fun j => t * Γ.F i j) *
      vecMulVec (Pi.single i 1) (fun j => u * Γ.F i j) = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    simp [F_self]
  have h2 : (fun j => (t + u) * Γ.F i j) = (fun j => t * Γ.F i j) + fun j => u * Γ.F i j := by
    funext j; simp [add_mul]
  rw [shear, shear, shear, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h, h2,
    Matrix.vecMulVec_add]
  simp only [Matrix.one_mul, Matrix.mul_one, add_zero]
  abel

lemma shear_zero (i : Fin n) : Γ.shear 0 i = 1 := by
  ext r j; simp [shear, vecMulVec_apply]

/-- `ρ(σ_i)`, the map `v_j ↦ v_j + F(v_i, v_j) v_i` (p. 10), with its inverse. -/
noncomputable def artin (i : Fin n) : (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := Γ.shear 1 i
  inv := Γ.shear (-1) i
  val_inv := by rw [shear_mul]; simp [shear_zero]
  inv_val := by rw [shear_mul]; simp [shear_zero]

/-- The printed formula for `ρ(σ_i)(v_j)`. -/
theorem artin_apply (i r j : Fin n) : (Γ.artin i).val r j =
    (if r = j then 1 else 0) +
      if r = i then (if i < j then Γ.a ℝ i j else if j < i then -Γ.a ℝ i j else 0) else 0 := by
  by_cases h : r = i <;> simp [artin, shear, F, Matrix.one_apply, vecMulVec_apply, h]

/-- The Artin element `ρ(σ_1^{s(1)} ⋯ σ_n^{s(n)})` (p. 10). -/
noncomputable def artinElement : Matrix (Fin n) (Fin n) ℝ :=
  (List.ofFn fun i => ((Γ.artin i) ^ (Γ.sign i : ℤ)).val).prod

/-- `f_i^{(-1)} = ρ(σ_i^{s(i)})` (p. 10). -/
theorem fMap_neg_one (i : Fin n) : Γ.fMap ℝ (-1) i = ((Γ.artin i) ^ (Γ.sign i : ℤ)).val := by
  have key : ∀ t : ℝ, t = Γ.s ℝ i → Γ.fMap ℝ (-1) i = Γ.shear t i := by
    rintro t rfl
    ext r j
    by_cases h : r = i
    · subst h
      rcases lt_trichotomy r j with h | rfl | h
      · simp [fMap, B, shear, F, U_apply, vecMulVec_apply, h, ne_of_lt h,
          ne_of_gt h, not_lt_of_gt h]
      · simp [fMap, B, shear, F, U_apply, vecMulVec_apply]
      · simp [fMap, B, shear, F, U_apply, vecMulVec_apply, h, ne_of_lt h,
          ne_of_gt h, not_lt_of_gt h, Γ.a_comm ℝ j r]
    · simp [fMap, shear, Matrix.one_apply, vecMulVec_apply, h]
  rcases Int.units_eq_one_or (Γ.sign i) with h | h
  · rw [key 1 (by simp [s, h]), h]; simp [artin]
  · rw [key (-1) (by simp [s, h]), h]; simp [artin]

/-- The Coxeter system of `(Γ, s)`: the reflection system of `B = U + Uᵀ` (p. 8). -/
noncomputable def coxeterSystem : ReflectionSystem n where
  B := Γ.U ℝ + (Γ.U ℝ)ᵀ
  B_symm := by rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  B_diag_ne_zero i := by
    have := Γ.s_ne_zero ℝ i
    simp only [Matrix.add_apply, transpose_apply, U_diag]
    intro h
    exact this (by linarith)

/-- The Coxeter element `ω = s_1 ⋯ s_n` (p. 8). -/
noncomputable def coxeterElement : Matrix (Fin n) (Fin n) ℝ :=
  ReflectionSystem.principalElement Γ.coxeterSystem

lemma howlettU_eq : ReflectionSystem.howlettU Γ.coxeterSystem.B = Γ.U ℝ := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [coxeterSystem, h, U_lower Γ ℝ h]
  · simp [coxeterSystem]
  · simp [not_lt_of_gt h, ne_of_gt h, U_lower Γ ℝ h]

/-- The second line of the printed formula for `s_i(v_j)` (p. 8). -/
theorem reflection_apply (i r j : Fin n) :
    ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B i r j =
      if i = j then (if r = j then -1 else 0)
      else (if r = j then 1 else 0) + if r = i then Γ.s ℝ i * Γ.a ℝ i j else 0 := by
  have hs := Γ.s_mul_self ℝ i
  have h0 := Γ.s_ne_zero ℝ i
  have hq : ∀ t : ℝ, 2 * t / (Γ.s ℝ i + Γ.s ℝ i) = Γ.s ℝ i * t := fun t => by
    rw [div_eq_iff (by intro h; exact h0 (by linarith))]
    linear_combination (-2 * t) * hs
  rw [ReflectionSystem.reflectionMatrix_apply]
  simp only [coxeterSystem, Matrix.add_apply, transpose_apply, U_diag, hq]
  rcases lt_trichotomy i j with h | rfl | h
  · by_cases hr : r = i <;> simp [U_apply, h, ne_of_lt h, ne_of_gt h, not_lt_of_gt h, hr]
  · by_cases hr : r = i
    · simp [hr, U_diag]; linear_combination (-2) * hs
    · simp [hr]
  · by_cases hr : r = i <;>
      simp [U_apply, h, ne_of_lt h, ne_of_gt h, not_lt_of_gt h, hr, Γ.a_comm ℝ j i]

end SignedGraph

end HironakaCoxeter
