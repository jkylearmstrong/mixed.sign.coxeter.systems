/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import MixedSignCoxeter

/-!
# Proofs of the ten headline theorems

The definitions and statements are those of `Headline.lean`, word for word
(`tests/test_headline.py` checks the text, `lake comparator` checks the meaning). The section
"Link to the library" shows that the definitions agree with the library's, and each theorem is
then a consequence of a library theorem.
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

/-! ## Link to the library -/

/-- The library's reflection system with form `B`. -/
def sys {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B) : ReflectionSystem n where
  B := B
  B_symm := hB.symm
  B_diag_ne_zero := hB.diag_ne_zero

lemma wordProd_eq {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B) (w : List (Fin n)) :
    wordProd B w = (sys hB).wordProd w := rfl

lemma mem_group {B : Matrix (Fin n) (Fin n) ℝ} (c : List (Fin n)) : wordProd B c ∈ group B :=
  Submonoid.list_prod_mem _ fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact Submonoid.subset_closure ⟨i, rfl⟩

lemma diagram_adj {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (i j : Fin n) :
    (diagram B).Adj i j ↔ i ≠ j ∧ B i j ≠ 0 := by
  simp [diagram, SimpleGraph.fromRel_adj, hB.apply i j]

lemma diagram_eq {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B) :
    diagram B = (sys hB).diagram := by
  ext i j
  simp [diagram_adj hB.symm, sys]

/-- The library's name for a sign. -/
def libSign (ε : ℤˣ) : MixedSignCoxeter.Sign := if ε = 1 then .pos else .neg

lemma libSign_toReal (ε : ℤˣ) : (libSign ε).toReal = ((ε : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [libSign, MixedSignCoxeter.Sign.toReal]

/-- The library's version of a graph. -/
def Graph.lib (Γ : Graph n) : MixedSignCoxeter.MixedSignCoxeterGraph n where
  sign i := libSign (Γ.sign i)
  weight := Γ.label
  weight_symm := Γ.label_symm
  weight_ge_two := Γ.two_le_label

lemma Graph.form_eq (Γ : Graph n) : Γ.form = Γ.lib.toBilinearForm := by
  ext i j
  simp only [form, lib, MixedSignCoxeter.MixedSignCoxeterGraph.toBilinearForm, of_apply,
    libSign_toReal]
  split_ifs
  · rfl
  · cases Γ.label i j <;> rfl

lemma Graph.isForm (Γ : Graph n) : IsReflectionForm Γ.form := by
  rw [Γ.form_eq]
  exact ⟨Γ.lib.toBilinearForm_symm, Γ.lib.toBilinearForm_diag_ne_zero⟩

lemma Graph.sys_eq (Γ : Graph n) : sys Γ.isForm = Γ.lib.toReflectionSystem := by
  simp only [sys, MixedSignCoxeter.MixedSignCoxeterGraph.toReflectionSystem, Γ.form_eq]

/-- Every graph of the library comes from a graph of this file. -/
def ofLib (Γ : MixedSignCoxeter.MixedSignCoxeterGraph n) : Graph n where
  sign i := if Γ.sign i = .pos then 1 else -1
  label := Γ.weight
  label_symm := Γ.weight_symm
  two_le_label := Γ.weight_ge_two

lemma lib_ofLib (Γ : MixedSignCoxeter.MixedSignCoxeterGraph n) : (ofLib Γ).lib = Γ := by
  cases Γ with
  | mk s w h₁ h₂ =>
    simp only [ofLib, Graph.lib, MixedSignCoxeter.MixedSignCoxeterGraph.mk.injEq, and_true]
    funext i
    change libSign (if s i = .pos then 1 else -1) = s i
    rcases s i with _ | _ <;> simp [libSign]

lemma form_ofLib (Γ : MixedSignCoxeter.MixedSignCoxeterGraph n) :
    (ofLib Γ).form = Γ.toBilinearForm := by
  rw [Graph.form_eq, lib_ofLib]

lemma Graph.lib_isClassical {Γ : Graph n} (h : Γ.IsClassical) : Γ.lib.IsClassical :=
  fun i => by simp [lib, libSign, h i]

lemma isSignedPerm_iff {P : Matrix (Fin n) (Fin n) ℝ} :
    IsSignedPerm P ↔ ∃ Q : ReflectionSystem.SignedPerm n, Q.toMatrix = P := by
  constructor
  · rintro ⟨σ, ε, hε, rfl⟩
    refine ⟨⟨σ, fun j => decide (ε j = -1)⟩, ?_⟩
    ext i j
    rcases hε j with h | h <;>
      norm_num [ReflectionSystem.SignedPerm.toMatrix_apply, ReflectionSystem.SignedPerm.signReal, h]
  · rintro ⟨Q, rfl⟩
    refine ⟨Q.perm, Q.signReal, fun j => ?_, rfl⟩
    cases h : Q.neg j <;> simp [ReflectionSystem.SignedPerm.signReal, h]

lemma isEigenvalue_iff {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ} :
    IsEigenvalue M μ ↔ MixedSignCoxeter.HasEigenC M μ := by
  rw [IsEigenvalue, ← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by simpa using h), hv⟩)

lemma spectralRadius_eq (M : Matrix (Fin n) (Fin n) ℝ) :
    spectralRadius M = ReflectionSystem.spectralRadius M := by
  simp only [spectralRadius, ReflectionSystem.spectralRadius, isEigenvalue_iff]

lemma zipIdx_filter_fst {α : Type*} (w : List α) (k i : ℕ) :
    ((w.zipIdx k).filter fun p => p.2 ≠ k + i).map Prod.fst = w.eraseIdx i := by
  induction w generalizing k i with
  | nil => simp
  | cons a w ih =>
    cases i with
    | zero =>
      have h : ∀ p ∈ w.zipIdx (k + 1), p.2 ≠ k + 0 := fun p hp => by
        have := List.le_snd_of_mem_zipIdx hp
        omega
      have h2 : (w.zipIdx (k + 1)).filter (fun p => p.2 ≠ k + 0) = w.zipIdx (k + 1) :=
        List.filter_eq_self.2 fun p hp => decide_eq_true (h p hp)
      rw [List.zipIdx_cons, List.filter_cons_of_neg (by simp), h2]
      simp
    | succ i =>
      have := ih (k + 1) i
      simp only [show k + 1 + i = k + (i + 1) by omega] at this
      rw [List.zipIdx_cons, List.filter_cons_of_pos (by simp), List.map_cons, this,
        List.eraseIdx_cons_succ]

lemma deleteTwo_aux {α : Type*} (w : List α) (k i j : ℕ) (hij : i < j) :
    ((w.zipIdx k).filter fun p => p.2 ≠ k + i ∧ p.2 ≠ k + j).map Prod.fst =
      (w.eraseIdx j).eraseIdx i := by
  induction w generalizing k i j with
  | nil => simp
  | cons a w ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero =>
      have h : (w.zipIdx (k + 1)).filter (fun p => p.2 ≠ k + 0 ∧ p.2 ≠ k + (j + 1)) =
          (w.zipIdx (k + 1)).filter (fun p => p.2 ≠ k + 1 + j) := by
        apply List.filter_congr
        intro p hp
        have := List.le_snd_of_mem_zipIdx hp
        simp only [decide_eq_decide]
        omega
      have h2 := zipIdx_filter_fst w (k + 1) j
      rw [← h] at h2
      simpa [List.zipIdx_cons] using h2
    | succ i =>
      have := ih (k + 1) i j (by omega)
      simp only [show k + 1 + i = k + (i + 1) by omega, show k + 1 + j = k + (j + 1) by omega]
        at this
      simpa [List.zipIdx_cons] using this

lemma deleteTwo_eq {α : Type*} (w : List α) {i j : ℕ} (hij : i < j) :
    MixedSignCoxeter.deleteTwo w i j = (w.eraseIdx j).eraseIdx i := by
  simpa [MixedSignCoxeter.deleteTwo] using deleteTwo_aux w 0 i j hij

lemma deletion_iff {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B) :
    Deletion B ↔ MixedSignCoxeter.SatisfiesDeletionProperty (sys hB) := by
  refine forall_congr' fun w => imp_congr Iff.rfl <| exists_congr fun i => exists_congr fun j =>
    and_congr_right fun hij => ?_
  rw [deleteTwo_eq w hij]
  rfl

lemma conjugate_iff {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} :
    Conjugate B₁ B₂ ↔ ∃ P : ReflectionSystem.SignedPerm n,
      B₂ = P.toMatrixᵀ * B₁ * P.toMatrix ∨ B₂ = -(P.toMatrixᵀ * B₁ * P.toMatrix) := by
  constructor
  · rintro ⟨P, hP, h⟩
    obtain ⟨Q, rfl⟩ := isSignedPerm_iff.1 hP
    exact ⟨Q, h⟩
  · rintro ⟨Q, h⟩
    exact ⟨_, isSignedPerm_iff.2 ⟨Q, rfl⟩, h⟩

lemma deletion_of_conjugate {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : IsReflectionForm B₁)
    (h₂ : IsReflectionForm B₂) (h : Conjugate B₁ B₂) (hd : Deletion B₁) : Deletion B₂ := by
  obtain ⟨P, hP⟩ := conjugate_iff.1 h
  exact (deletion_iff h₂).2
    (MixedSignCoxeter.deletion_invariant_of_O_pm_conjugate (sys h₁) (sys h₂) P hP
      ((deletion_iff h₁).1 hd))

/-- The witness for Theorem 1.2 and Corollary 1.3: `Ã₋₂` with a tail of positive nodes. -/
lemma exists_tail (hn : 3 ≤ n) :
    ∃ Γ : Graph n, (diagram Γ.form).Connected ∧ ¬ Deletion Γ.form := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨ofLib (MixedSignCoxeter.tildeAminus2Tail k), ?_, fun h => ?_⟩
  · have hadj : ∀ i j : Fin (3 + k), i.val + 1 = j.val →
        (diagram (ofLib (MixedSignCoxeter.tildeAminus2Tail k)).form).Adj i j := by
      intro i j hij
      have hne : i ≠ j := fun h => by subst h; omega
      rw [diagram_adj (Graph.isForm _).symm, form_ofLib]
      refine ⟨hne, ?_⟩
      have hw : (MixedSignCoxeter.tildeAminus2Tail k).weight i j = some 3 := by
        by_cases h3 : i.val < 3 ∧ j.val < 3
        · simp [MixedSignCoxeter.tildeAminus2Tail, h3]
        · simp only [MixedSignCoxeter.tildeAminus2Tail, h3, ite_false]
          rw [ite_eq_left ⟨by omega, by omega, Or.inl hij⟩]
      simp [MixedSignCoxeter.MixedSignCoxeterGraph.toBilinearForm, hne, hw,
        MixedSignCoxeter.edgeEntry]
    have : Nonempty (Fin (3 + k)) := ⟨⟨0, by omega⟩⟩
    have h0 : ∀ (m : ℕ) (hm : m < 3 + k),
        (diagram (ofLib (MixedSignCoxeter.tildeAminus2Tail k)).form).Reachable
          ⟨0, by omega⟩ ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans (hadj ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl).reachable
    exact ⟨fun i j => (h0 i i.2).symm.trans (h0 j j.2)⟩
  · have := (deletion_iff (Graph.isForm _)).1 h
    rw [Graph.sys_eq, lib_ofLib] at this
    exact (MixedSignCoxeter.theorem_1_2_tail_family k).2.2 this

lemma isConnected_sys {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B)
    (h : (diagram B).Connected) : (sys hB).IsConnected := by
  intro i j
  obtain ⟨p⟩ := h.preconnected i j
  induction p with
  | nil => exact .refl
  | cons hadj _ ih => exact .head ((diagram_adj hB.symm _ _).1 hadj).2 ih

lemma form_diag (Γ : Graph n) (i : Fin n) : Γ.form i i = 2 * ((Γ.sign i : ℤ) : ℝ) := by
  simp [Graph.form]

/-! ## The theorems -/

/-- **Theorem 1.1** (Howlett's formula): `s₁ s₂ ⋯ sₙ = -U⁻¹ Uᵀ`, where `U` is the upper triangle
of `B` with the diagonal halved. -/
theorem theorem_1_1 {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B) :
    let U : Matrix (Fin n) (Fin n) ℝ :=
      of fun i j => if i < j then B i j else if i = j then B i i / 2 else 0
    wordProd B (List.finRange n) = -U⁻¹ * Uᵀ := by
  have h := ReflectionSystem.howlett_principalElement_eq_neg_inv_mul_transpose (sys hB)
  have hw : (sys hB).principalElement = wordProd B (List.finRange n) := by
    rw [ReflectionSystem.principalElement_eq_ofPerm_one, wordProd_eq hB]
    simp [ReflectionSystem.principalElementOfPerm]
  rw [hw] at h
  exact h

/-- **Theorem 1.2**: in every rank from 3 on, some connected mixed-sign Coxeter system does not
have the Deletion Property. -/
theorem theorem_1_2 (hn : 3 ≤ n) :
    ∃ Γ : Graph n, (diagram Γ.form).Connected ∧ ¬ Deletion Γ.form := by
  exact exists_tail hn

/-- **Corollary 1.3**: in every rank from 3 on, some connected mixed-sign Coxeter system is
conjugate neither to a Coxeter system nor to the system of a classical graph. -/
theorem corollary_1_3 (hn : 3 ≤ n) :
    ∃ Γ : Graph n, (diagram Γ.form).Connected ∧
      (∀ B, IsReflectionForm B → IsCoxeterSystem B → ¬ Conjugate B Γ.form) ∧
      ∀ Γ' : Graph n, Γ'.IsClassical → ¬ Conjugate Γ'.form Γ.form := by
  obtain ⟨Γ, hc, hd⟩ := exists_tail hn
  refine ⟨Γ, hc, fun B hB hcox h => hd ?_, fun Γ' hΓ' h => hd ?_⟩
  · exact deletion_of_conjugate hB Γ.isForm h
      ((deletion_iff hB).2 ((MixedSignCoxeter.theorem_3_9_classical_iff_deletion (sys hB)).1 hcox))
  · refine deletion_of_conjugate Γ'.isForm Γ.isForm h ((deletion_iff Γ'.isForm).2 ?_)
    rw [Γ'.sys_eq]
    exact (MixedSignCoxeter.RootPositivity.classical_graph_isClassicalCoxeter
      (Graph.lib_isClassical hΓ')).2.1

/-- **Theorem 1.4**: if the diagram is bipartite, then changing the sign of every node gives a
conjugate system. -/
theorem theorem_1_4 {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B)
    (hbip : (diagram B).IsBipartite) :
    Conjugate B (of fun i j => if i = j then -B i j else B i j) := by
  obtain ⟨c⟩ := hbip
  let G : ReflectionSystem.BipartiteReflectionSystem n :=
    { sys hB with
      part := fun i => decide (c i = 0)
      bipartite_edges := fun i j hij hne => by
        by_contra h
        have := c.valid ((diagram_adj hB.symm i j).2 ⟨hne, h⟩)
        simp only [decide_eq_decide] at hij
        omega }
  refine ⟨ReflectionSystem.bipartiteConjugator G.part,
    ⟨1, fun j => if G.part j then -1 else 1, fun j => by cases h : G.part j <;> simp [h], ?_⟩, Or.inr ?_⟩
  · ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · have h := ReflectionSystem.bipartite_conjugation_theorem G
    change _ = -((ReflectionSystem.bipartiteConjugator G.part)ᵀ * G.B * _)
    rw [h, neg_neg]
    rfl

/-- **Theorem 1.6**: for even `n`, the cycles `Ãₙ` and `Ã₋ₙ` are not conjugate. -/
theorem theorem_1_6 (hn : Even n) (h2 : 2 ≤ n) :
    ¬ Conjugate (cycle 1 n).form (cycle (-1) n).form := by
  have h1 : (cycle 1 n).form = MixedSignCoxeter.cyclePosForm (n + 1) := by
    rw [← (MixedSignCoxeter.definition_3_24_cycle_forms (n + 1) (by omega)).1, Graph.form_eq]
    rfl
  have h2' : (cycle (-1) n).form = MixedSignCoxeter.cycleNegForm (n + 1) := by
    rw [← (MixedSignCoxeter.definition_3_24_cycle_forms (n + 1) (by omega)).2, Graph.form_eq]
    rfl
  have h := MixedSignCoxeter.oddCycle_not_O_conjugate (n + 1) hn.add_one
  rw [conjugate_iff, h1, h2']
  rintro ⟨P, hP | hP⟩
  · exact h.1 ⟨P, hP.symm⟩
  · exact h.2 ⟨P, by rw [hP, neg_neg]⟩

/-- **Theorem 1.7**: some bipartite mixed-sign Coxeter graph has a bipartite principal element
(first the nodes of one colour, then those of the other) whose spectral radius is not the
smallest among its principal elements. -/
theorem theorem_1_7 :
    ∃ (n : ℕ) (Γ : Graph n) (colour : Fin n → Bool) (a b w : List (Fin n)),
      (∀ i j, (diagram Γ.form).Adj i j → colour i ≠ colour j) ∧
      (∀ i ∈ a, colour i = true) ∧ (∀ i ∈ b, colour i = false) ∧
      IsPrincipalWord (a ++ b) ∧ IsPrincipalWord w ∧
      spectralRadius (wordProd Γ.form w) < spectralRadius (wordProd Γ.form (a ++ b)) := by
  obtain ⟨Γ, G, a, b, w, hG, ha, hb, hab, hw, hlt, _⟩ :=
    MixedSignCoxeter.theorem_3_34_bipartite_not_minimal
  refine ⟨6, ofLib Γ, G.part, a, b, w, fun i j hadj hc => ?_, ha, hb, hab, hw, ?_⟩
  · obtain ⟨hne, h⟩ := (diagram_adj (Graph.isForm _).symm i j).1 hadj
    rw [form_ofLib] at h
    refine h ?_
    have := G.bipartite_edges i j hc hne
    rwa [hG] at this
  · rw [spectralRadius_eq, spectralRadius_eq, form_ofLib]
    exact hlt

/-- **Theorem 2.58**: if the diagram is a tree, then all principal elements are conjugate in
`W`. -/
theorem theorem_2_58 {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B)
    (htree : (diagram B).IsTree) {w₁ w₂ : List (Fin n)}
    (h₁ : IsPrincipalWord w₁) (h₂ : IsPrincipalWord w₂) :
    ∃ g ∈ group B, g * wordProd B w₁ = wordProd B w₂ * g := by
  rw [diagram_eq hB] at htree
  obtain ⟨c, hc⟩ := ReflectionSystem.theorem_2_58_principal_conj_of_isTree (sys hB) htree h₁ h₂
  exact ⟨wordProd B c, mem_group c, hc⟩

/-- **Theorem 3.9**: being a Coxeter system, the Deletion Property and the Exchange Property
are equivalent. -/
theorem theorem_3_9 {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsReflectionForm B) :
    [IsCoxeterSystem B, Deletion B, Exchange B].TFAE := by
  tfae_have 1 ↔ 2 :=
    (MixedSignCoxeter.theorem_3_9_classical_iff_deletion (sys hB)).trans (deletion_iff hB).symm
  tfae_have 1 ↔ 3 := MixedSignCoxeter.theorem_3_9_classical_iff_exchange (sys hB)
  tfae_finish

/-- **Corollary 3.18**: a connected graph with a positive and a negative node has an infinite
group. -/
theorem corollary_3_18 (Γ : Graph n) (hconn : (diagram Γ.form).Connected)
    (hpos : ∃ i, Γ.sign i = 1) (hneg : ∃ j, Γ.sign j = -1) :
    Infinite (group Γ.form) := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  refine not_finite_iff_infinite.1 (ReflectionSystem.corollary_3_18_mixed_sign_infinite
    (sys Γ.isForm) (isConnected_sys _ hconn) i j ?_ ?_)
  · change 0 < Γ.form i i
    norm_num [form_diag, hi]
  · change Γ.form j j < 0
    norm_num [form_diag, hj]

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
  have h := MixedSignCoxeter.theorem_3_27_general Γ.lib (Graph.lib_isClassical hΓ) hw
  rw [← Γ.form_eq] at h
  have hw' : Γ.lib.toReflectionSystem.wordProd w = wordProd Γ.form w := by
    rw [← Γ.sys_eq]; rfl
  simp only [hw', ← isEigenvalue_iff] at h
  have hH : Γ.form.IsHermitian := Γ.isForm.symm
  have hpd : Γ.form.PosDef ↔ MixedSignCoxeter.FormSpherical Γ.form := by
    rw [Matrix.posDef_iff_dotProduct_mulVec, and_iff_right hH]
    simp [MixedSignCoxeter.FormSpherical, MixedSignCoxeter.qf]
  have hps : Γ.form.PosSemidef ↔ ∀ v, 0 ≤ MixedSignCoxeter.qf Γ.form v := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hH]
    simp [MixedSignCoxeter.qf]
  refine ⟨hpd.trans h.1, Iff.trans ?_ h.2.1, Iff.trans ?_ h.2.2⟩
  · rw [hpd, hps, MixedSignCoxeter.FormAffine, MixedSignCoxeter.FormSpherical]
    refine and_congr_right fun hnn => ?_
    push Not
    exact exists_congr fun v => and_congr_right fun _ => ⟨fun h => le_antisymm h (hnn v), le_of_eq⟩
  · rw [hps, MixedSignCoxeter.FormIndefinite]
    push Not
    refine ⟨fun ⟨v, hv⟩ => ⟨?_, v, hv⟩, fun h => h.2⟩
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨i⟩ := hn
      refine ⟨Pi.single i 1, ?_⟩
      simp [MixedSignCoxeter.qf, form_diag, hΓ i]
    · rw [not_nonempty_iff] at hn
      simp [MixedSignCoxeter.qf, dotProduct] at hv

end Headline
