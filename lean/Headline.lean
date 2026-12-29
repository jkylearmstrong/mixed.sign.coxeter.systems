/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Ten headline theorems, stated from scratch

This file is for a reader who wants to compare the formalization with the dissertation:
Johnathon Kyle Armstrong, *Principal Elements of Mixed-Sign Coxeter Systems* (FSU, 2012).

It imports Mathlib and nothing from this project, so every definition that the theorems use
is written out below. The proofs are left as `sorry` on purpose. `HeadlineSolution.lean` has
the same definitions and statements with proofs, and `lake comparator` checks that the two
files agree and that the proofs are complete.

`Challenge.lean` is the long version: it covers every formalized statement, but it uses the
library's own definitions.

Nodes are numbered from `0`, so the dissertation's `s₁, …, sₙ` are `s₀, …, sₙ₋₁` here.
-/

@[expose] public section

open Matrix

namespace Headline

variable {n : ℕ}

/-! ## Reflection systems (Section 2.2) -/

/-- Definition 2.18: a reflection system is given by its form, a symmetric matrix `B` with no
zero on the diagonal. The reflections and the group are computed from `B` (Remark 2.19). -/
structure IsReflectionForm (B : Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : B.IsSymm
  diag_ne_zero : ∀ i, B i i ≠ 0

/-- Definition 2.4: the matrix of the reflection `sᵢ(v) = v - 2 B(eᵢ, v) / B(eᵢ, eᵢ) eᵢ`. -/
noncomputable def refl (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  of fun r c => (if r = c then 1 else 0) - (if r = i then 2 * B i c / B i i else 0)

/-- Definition 2.15: the element `s_{i₁} s_{i₂} ⋯` of a word `[i₁, i₂, …]`. -/
noncomputable def wordProd (B : Matrix (Fin n) (Fin n) ℝ) (w : List (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (w.map (refl B)).prod

/-- Definition 2.10: the reflection group `W`. Each `sᵢ` is its own inverse, so the matrices
that are products of reflections already form a group. -/
noncomputable def group (B : Matrix (Fin n) (Fin n) ℝ) : Submonoid (Matrix (Fin n) (Fin n) ℝ) :=
  Submonoid.closure (Set.range (refl B))

/-- The reflection diagram: an edge joins `i` and `j` when `B(eᵢ, eⱼ) ≠ 0`. -/
def diagram (B : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => B i j ≠ 0

/-- Definition 2.8: the elements of `𝒪`, matrices with one entry `±1` in each row and column. -/
def IsSignedPerm (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) ∧
    P = of fun i j => if i = σ j then ε j else 0

/-- Definition 2.29: conjugate reflection systems, `B₂ = ± Pᵀ B₁ P` with `P ∈ 𝒪`. -/
def Conjugate (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P, IsSignedPerm P ∧ (B₂ = Pᵀ * B₁ * P ∨ B₂ = -(Pᵀ * B₁ * P))

/-- Definition 2.53: a word for a principal element uses every node exactly once. -/
def IsPrincipalWord (w : List (Fin n)) : Prop :=
  w.Nodup ∧ ∀ i, i ∈ w

/-- A complex eigenvalue of a real matrix. -/
def IsEigenvalue (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) : Prop :=
  μ ∈ spectrum ℂ (M.map Complex.ofReal)

/-- Definition 2.61: the largest modulus of an eigenvalue. -/
noncomputable def spectralRadius (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r | ∃ μ, IsEigenvalue M μ ∧ r = ‖μ‖}

/-! ## Mixed-sign Coxeter graphs (Section 3.1) -/

/-- Definition 3.1: each node has a sign, and each pair of nodes a label `m ≥ 2` or `∞`
(written `none`). The label `2` means that there is no edge. -/
structure Graph (n : ℕ) where
  sign : Fin n → ℤˣ
  label : Fin n → Fin n → Option ℕ
  label_symm : ∀ i j, label i j = label j i
  two_le_label : ∀ i j m, label i j = some m → 2 ≤ m

/-- Definition 3.2: the form of a graph has `±2` on the diagonal and `-2 cos(π/m)` off it,
with `-2` for `m = ∞`. -/
noncomputable def Graph.form (Γ : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j =>
    if i = j then 2 * ((Γ.sign i : ℤ) : ℝ)
    else match Γ.label i j with
      | none => -2
      | some m => -2 * Real.cos (Real.pi / m)

/-- Definition 3.4: a classical graph has only positive nodes. -/
def Graph.IsClassical (Γ : Graph n) : Prop :=
  ∀ i, Γ.sign i = 1

/-- Definition 3.24: the cycle with `n + 1` nodes, all of sign `ε`, and every edge labelled `3`.
This is `Ãₙ` for `ε = 1` and `Ã₋ₙ` for `ε = -1`. -/
def cycle (ε : ℤˣ) (n : ℕ) : Graph (n + 1) where
  sign _ := ε
  label i j := if j = i + 1 ∨ i = j + 1 then some 3 else some 2
  label_symm _ _ := ite_congr (propext or_comm) (fun _ => rfl) fun _ => rfl
  two_le_label _ _ _ h := (ite_eq_or_eq _ _ _).elim
    (fun e => Option.some.inj (e.symm.trans h) ▸ Nat.le_succ 2)
    fun e => Option.some.inj (e.symm.trans h) ▸ Nat.le_refl 2

/-! ## Coxeter systems, deletion and exchange (Section 3.2) -/

/-- "Classical Coxeter system" in Theorem 3.9: the reflections give a faithful Coxeter
presentation, for some Coxeter matrix. -/
def IsCoxeterSystem (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (M : CoxeterMatrix (Fin n)) (φ : M.Group →* Matrix (Fin n) (Fin n) ℝ),
    Function.Injective φ ∧ ∀ i, φ (M.simple i) = refl B i

/-- Definition 3.7, the Deletion Property: if a word is equal in `W` to a shorter one, then
two of its letters can be deleted without changing the element. -/
def Deletion (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ w : List (Fin n), (∃ u : List (Fin n), u.length < w.length ∧ wordProd B w = wordProd B u) →
    ∃ i j, i < j ∧ j < w.length ∧ wordProd B ((w.eraseIdx j).eraseIdx i) = wordProd B w

/-- Definition 3.8, the Exchange Property: if `w` is reduced and `s w` is not, then `s w` is
`w` with one letter deleted. -/
def Exchange (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (s : Fin n) (w : List (Fin n)),
    (∀ u : List (Fin n), u.length < w.length → wordProd B w ≠ wordProd B u) →
    (∃ u : List (Fin n), u.length < (s :: w).length ∧ wordProd B (s :: w) = wordProd B u) →
    ∃ k, k < w.length ∧ wordProd B (s :: w) = wordProd B (w.eraseIdx k)

/-! ## The theorems -/

/-- **Theorem 1.1** (Howlett's formula): `s₁ s₂ ⋯ sₙ = -U⁻¹ Uᵀ`, where `U` is the upper triangle
of `B` with the diagonal halved. -/
theorem theorem_1_1 {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B) :
    let U : Matrix (Fin n) (Fin n) ℝ :=
      of fun i j => if i < j then B i j else if i = j then B i i / 2 else 0
    wordProd B (List.finRange n) = -U⁻¹ * Uᵀ := by
  sorry

/-- **Theorem 1.2**: in every rank from 3 on, some connected mixed-sign Coxeter system does not
have the Deletion Property. -/
theorem theorem_1_2 (hn : 3 ≤ n) :
    ∃ Γ : Graph n, (diagram Γ.form).Connected ∧ ¬ Deletion Γ.form := by
  sorry

/-- **Corollary 1.3**: in every rank from 3 on, some connected mixed-sign Coxeter system is
conjugate neither to a Coxeter system nor to the system of a classical graph. -/
theorem corollary_1_3 (hn : 3 ≤ n) :
    ∃ Γ : Graph n, (diagram Γ.form).Connected ∧
      (∀ B, IsReflectionForm B → IsCoxeterSystem B → ¬ Conjugate B Γ.form) ∧
      ∀ Γ' : Graph n, Γ'.IsClassical → ¬ Conjugate Γ'.form Γ.form := by
  sorry

/-- **Theorem 1.4**: if the diagram is bipartite, then changing the sign of every node gives a
conjugate system. -/
theorem theorem_1_4 {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B)
    (hbip : (diagram B).IsBipartite) :
    Conjugate B (of fun i j => if i = j then -B i j else B i j) := by
  sorry

/-- **Theorem 1.6**: for even `n`, the cycles `Ãₙ` and `Ã₋ₙ` are not conjugate. -/
theorem theorem_1_6 (hn : Even n) (h2 : 2 ≤ n) :
    ¬ Conjugate (cycle 1 n).form (cycle (-1) n).form := by
  sorry

/-- **Theorem 1.7**: some bipartite mixed-sign Coxeter graph has a bipartite principal element
(first the nodes of one colour, then those of the other) whose spectral radius is not the
smallest among its principal elements. -/
theorem theorem_1_7 :
    ∃ (n : ℕ) (Γ : Graph n) (colour : Fin n → Bool) (a b w : List (Fin n)),
      (∀ i j, (diagram Γ.form).Adj i j → colour i ≠ colour j) ∧
      (∀ i ∈ a, colour i = true) ∧ (∀ i ∈ b, colour i = false) ∧
      IsPrincipalWord (a ++ b) ∧ IsPrincipalWord w ∧
      spectralRadius (wordProd Γ.form w) < spectralRadius (wordProd Γ.form (a ++ b)) := by
  sorry

/-- **Theorem 2.58**: if the diagram is a tree, then all principal elements are conjugate in
`W`. -/
theorem theorem_2_58 {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B)
    (htree : (diagram B).IsTree) {w₁ w₂ : List (Fin n)}
    (h₁ : IsPrincipalWord w₁) (h₂ : IsPrincipalWord w₂) :
    ∃ g ∈ group B, g * wordProd B w₁ = wordProd B w₂ * g := by
  sorry

/-- **Theorem 3.9**: being a Coxeter system, the Deletion Property and the Exchange Property
are equivalent. -/
theorem theorem_3_9 {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B) :
    [IsCoxeterSystem B, Deletion B, Exchange B].TFAE := by
  sorry

/-- **Corollary 3.18**: a connected graph with a positive and a negative node has an infinite
group. -/
theorem corollary_3_18 (Γ : Graph n) (hconn : (diagram Γ.form).Connected)
    (hpos : ∃ i, Γ.sign i = 1) (hneg : ∃ j, Γ.sign j = -1) :
    Infinite (group Γ.form) := by
  sorry

/-- **Theorem 3.27**: for a classical graph, the eigenvalues of any principal element `w` decide
whether the form is positive definite (spherical), positive semidefinite and degenerate
(affine), or neither (hyperbolic or higher rank). -/
theorem theorem_3_27 (Γ : Graph n) (hΓ : Γ.IsClassical) {w : List (Fin n)}
    (hw : IsPrincipalWord w) :
    (Γ.form.PosDef ↔ (∀ μ, IsEigenvalue (wordProd Γ.form w) μ → ‖μ‖ = 1) ∧
      ¬ IsEigenvalue (wordProd Γ.form w) 1) ∧
    (Γ.form.PosSemidef ∧ ¬ Γ.form.PosDef ↔
      (∀ μ, IsEigenvalue (wordProd Γ.form w) μ → ‖μ‖ = 1) ∧
        IsEigenvalue (wordProd Γ.form w) 1) ∧
    (¬ Γ.form.PosSemidef ↔ ∃ x : ℝ, 1 < x ∧ IsEigenvalue (wordProd Γ.form w) x) := by
  sorry

end Headline
