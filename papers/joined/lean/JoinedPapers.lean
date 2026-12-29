/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HironakaCoxeter
public import ValdiviaPenner

@[expose] public section

/-!
# Where the three papers meet

The dissertation (`MixedSignCoxeter`), arXiv:1110.1013 (`HironakaCoxeter`) and arXiv:1006.4409
(`ValdiviaPenner`). Each join is a theorem that two definitions agree, with the hypotheses it needs.

* `join_form`, `join_coxeterElement`: a signed graph of 1110.1013 is a simply-laced mixed-sign
  Coxeter graph of the dissertation, with the same form and the same Coxeter element.
* `join_specRadius`: the spectral radius is the same number in the three libraries.
* `join_twist`: the twist matrix of 1006.4409 is the transpose of Penner's matrix `1 + e_x i(x, ·)`.
* `join_penner`: if every edge joins a plus to a minus vertex and the plus vertices come first, the
  Artin element of 1110.1013 is the product of Penner's matrices.
* `join_penner_fails`: in the cyclic order of the alternating 4-cycle the two are different, and so
  are their traces. The hypothesis on the order is needed.
* `radius_le_colSum`, `radius_minus_plus`: statements that use all three papers.
-/

open Matrix HironakaCoxeter ValdiviaPenner MixedSignCoxeter

namespace JoinedPapers

variable {n : ℕ} (Γ : SignedGraph n)

/-! ### The dissertation and 1110.1013 -/

/-- The sign `±1` as the dissertation's `Sign`. -/
def toSign (u : ℤˣ) : Sign := if u = 1 then .pos else .neg

lemma toSign_toReal (u : ℤˣ) : (toSign u).toReal = ((u : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [toSign, Sign.toReal]

open scoped Classical in
/-- The dissertation's graph: an edge gets the label `3` and a missing edge the label `2`. -/
noncomputable def toMixedSign : MixedSignCoxeterGraph n where
  sign i := toSign (Γ.sign i)
  weight i j := if Γ.graph.Adj i j then some 3 else some 2
  weight_symm i j := by by_cases h : Γ.graph.Adj i j <;> simp [h, Γ.graph.adj_comm j i]
  weight_ge_two i j m h := by split_ifs at h <;> simp at h <;> omega

/-- **Join 1**: the two forms are equal, with no factor. -/
theorem join_form : (toMixedSign Γ).toReflectionSystem = Γ.coxeterSystem := by
  have h : (toMixedSign Γ).toBilinearForm = Γ.coxeterSystem.B := by
    ext i j
    simp only [MixedSignCoxeterGraph.toBilinearForm, of_apply, toMixedSign, toSign_toReal,
      SignedGraph.coxeterSystem, Matrix.add_apply, transpose_apply, SignedGraph.U_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · by_cases hadj : Γ.graph.Adj i j <;>
        simp [h, ne_of_lt h, ne_of_gt h, not_lt_of_gt h, SignedGraph.a, hadj, edgeEntry]
    · simp [SignedGraph.s]; ring
    · by_cases hadj : Γ.graph.Adj i j
      · simp [h, ne_of_lt h, ne_of_gt h, not_lt_of_gt h, SignedGraph.a, hadj, hadj.symm, edgeEntry]
      · have : ¬Γ.graph.Adj j i := fun h' => hadj h'.symm
        simp [h, ne_of_lt h, ne_of_gt h, not_lt_of_gt h, SignedGraph.a, hadj, this, edgeEntry]
  have key : ∀ S T : ReflectionSystem n, S.B = T.B → S = T := by
    rintro ⟨B, _, _⟩ ⟨B', _, _⟩ h; cases h; rfl
  exact key _ _ h

/-- **Join 2**: the Coxeter elements are equal, in the same node order. -/
theorem join_coxeterElement :
    ReflectionSystem.principalElement (toMixedSign Γ).toReflectionSystem = Γ.coxeterElement := by
  rw [join_form]; rfl

/-! ### The spectral radius -/

/-- **Join 3**: 1006.4409's spectral radius (Mathlib's) is the dissertation's, which 1110.1013's
library also uses. -/
theorem join_specRadius [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    specRadius M = ReflectionSystem.spectralRadius M := specRadius_eq_spectralRadius M

/-! ### Penner's matrices -/

/-- Penner's matrix `1 + e_a S_a`, on columns. -/
def pennerMatrix {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) (a : ι) : Matrix ι ι ℝ :=
  1 + vecMulVec (Pi.single a 1) (S a)

/-- **Join 4**: 1006.4409 writes images in rows, so its twist matrix is the transpose. -/
theorem join_twist {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
    (P : PennerData C D) {m : ℕ} (x : ZMod m × Curve C D) :
    P.twist x = (pennerMatrix (of fun y z => (P.inter y z : ℝ)) x)ᵀ := by
  ext y z
  by_cases h : z = x
  · subst h
    simp [PennerData.twist, pennerMatrix, vecMulVec_apply, Matrix.one_apply, eq_comm]
  · simp [PennerData.twist, pennerMatrix, vecMulVec_apply, Matrix.one_apply, h, eq_comm]

/-- The adjacency matrix as unsigned crossing numbers. -/
noncomputable def crossings : Matrix (Fin n) (Fin n) ℝ := of fun i j => Γ.a ℝ i j

/-- Every edge joins vertices of different signs: twists about `C` are positive, about `D` negative. -/
def Alternating : Prop := ∀ i j, Γ.graph.Adj i j → Γ.sign i ≠ Γ.sign j

/-- The plus vertices come before their minus neighbors. -/
def PlusFirst : Prop := ∀ i j, Γ.graph.Adj i j → i < j → Γ.sign i = 1

/-- The product of Penner's matrices over the vertices in order. -/
noncomputable def pennerProduct : Matrix (Fin n) (Fin n) ℝ :=
  (List.ofFn (pennerMatrix (crossings Γ))).prod

/-- **Join 5**: for an alternating graph with the plus vertices first, the Artin element of
1110.1013 is the product of Penner's matrices of 1006.4409 (up to the transpose of Join 4). -/
theorem join_penner (ha : Alternating Γ) (hp : PlusFirst Γ) :
    Γ.artinElement = pennerProduct Γ := by
  have hs : (crossings Γ).IsSymm := by ext i j; exact Γ.a_comm ℝ j i
  have hU : MixedSignCoxeter.ProductFormula.pennerForm (Γ.s ℝ) (crossings Γ) = Γ.U ℝ := by
    ext i j
    rw [MixedSignCoxeter.ProductFormula.pennerForm_apply, SignedGraph.U_apply]
    by_cases h1 : i = j
    · simp [h1]
    · by_cases h2 : i < j
      · by_cases hadj : Γ.graph.Adj i j
        · simp [h1, h2, crossings, SignedGraph.s, hp i j hadj h2]
        · simp [h1, h2, crossings, SignedGraph.a, hadj]
      · simp [h1, h2]
  have h := MixedSignCoxeter.ProductFormula.pennerForm_mul_prod (Γ.s ℝ) (crossings Γ)
    (Γ.s_mul_self ℝ) hs (by
      intro i j hij
      have hadj : Γ.graph.Adj i j := by
        by_contra h; exact hij (by simp [crossings, SignedGraph.a, h])
      have := ha i j hadj
      rcases Int.units_eq_one_or (Γ.sign i) with h | h <;>
        rcases Int.units_eq_one_or (Γ.sign j) with h' | h' <;> simp_all [SignedGraph.s])
  rw [hU] at h
  have h' := congrArg ((Γ.U ℝ)⁻¹ * ·) h
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Γ.isUnit_det_U ℝ), Matrix.one_mul] at h'
  rw [Γ.artinElement_eq, ← h']
  rfl

/-- The alternating 4-cycle `0 - 1 - 2 - 3 - 0` in cyclic order. -/
def cyclicSquare : SignedGraph 4 where
  graph := SimpleGraph.fromRel fun i j => j = i + 1
  sign i := if i = 0 ∨ i = 2 then 1 else -1

/-- **Where Join 5 fails**: the cyclic order of the alternating 4-cycle does not put the plus
vertices first. The Artin element has trace `7` and Penner's product has trace `9`, so they are not
even conjugate. -/
theorem join_penner_fails : Alternating cyclicSquare ∧
    cyclicSquare.artinElement.trace = 7 ∧ (pennerProduct cyclicSquare).trace = 9 := by
  have hA : (of fun i j => cyclicSquare.a ℝ i j) =
      !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SignedGraph.a, cyclicSquare]
  have ha : ∀ i j, cyclicSquare.a ℝ i j =
      (!![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j :=
    fun i j => congrFun (congrFun hA i) j
  have hs : ∀ i, cyclicSquare.s ℝ i = ![1, -1, 1, -1] i := by
    intro i; fin_cases i <;> simp [SignedGraph.s, cyclicSquare]
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [cyclicSquare] at h ⊢
  · have hf : ∀ i, cyclicSquare.fMap ℝ (-1) i =
        ![!![1, 1, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
          !![1, 0, 0, 0; 1, 1, -1, 0; 0, 0, 1, 0; 0, 0, 0, 1],
          !![1, 0, 0, 0; 0, 1, 0, 0; 0, -1, 1, 1; 0, 0, 0, 1],
          !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 1, 1]] i := by
      intro i
      ext r j
      fin_cases i <;> fin_cases r <;> fin_cases j <;>
        simp [SignedGraph.fMap, SignedGraph.B, SignedGraph.U_apply, ha, hs]
    rw [SignedGraph.artinElement, ← funext cyclicSquare.fMap_neg_one, funext hf]
    simp [List.ofFn_succ, Matrix.trace, Fin.sum_univ_four]
    norm_num
  · have hf : ∀ i, pennerMatrix (crossings cyclicSquare) i =
        ![!![1, 1, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
          !![1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1],
          !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 1; 0, 0, 0, 1],
          !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 1, 1]] i := by
      intro i
      ext r j
      rw [crossings, hA]
      fin_cases i <;> fin_cases r <;> fin_cases j <;>
        simp [pennerMatrix, vecMulVec_apply]
    rw [pennerProduct, funext hf]
    simp [List.ofFn_succ, Matrix.trace, Fin.sum_univ_four]
    norm_num

/-! ### Statements that need all three papers -/

lemma pennerProduct_nonneg (i j : Fin n) : 0 ≤ pennerProduct Γ i j := by
  have key : ∀ l : List (Matrix (Fin n) (Fin n) ℝ), (∀ M ∈ l, ∀ i j, 0 ≤ M i j) →
      ∀ i j, 0 ≤ l.prod i j := by
    intro l
    induction l with
    | nil => intro _ i j; simp only [List.prod_nil, Matrix.one_apply]; split_ifs <;> simp
    | cons M l ih =>
      intro h i j
      rw [List.prod_cons]
      exact mul_entries_nonneg (h M (by simp)) (ih fun N hN => h N (by simp [hN])) i j
  refine key _ ?_ i j
  intro M hM a b
  obtain ⟨v, rfl⟩ := (List.mem_ofFn' _ _).mp hM
  have h1 : 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h2 : 0 ≤ (Pi.single v 1 : Fin n → ℝ) a := by
    rw [Pi.single_apply]; split_ifs <;> simp
  have h3 : 0 ≤ crossings Γ v b := by
    simp only [crossings, of_apply, SignedGraph.a]; split_ifs <;> simp
  simpa [pennerMatrix, vecMulVec_apply] using add_nonneg h1 (mul_nonneg h2 h3)

/-- **All three papers.** For an alternating graph with the plus vertices first, the spectral radius
of the dissertation's principal element is at most the largest column sum of Penner's product. The
steps are Theorem 1.1, Proposition 2.6 of 1110.1013, Join 5, and Lemma 2.2 of 1006.4409. -/
theorem radius_le_colSum [NeZero n] (ha : Alternating Γ) (hp : PlusFirst Γ) {P : ℝ}
    (hP : ∀ j, ∑ i, pennerProduct Γ i j ≤ P) :
    ReflectionSystem.spectralRadius
      (ReflectionSystem.principalElement (toMixedSign Γ).toReflectionSystem) ≤ P := by
  rw [join_coxeterElement, ← Γ.proposition_2_12, join_penner Γ ha hp, ← join_specRadius]
  exact specRadius_le_of_colSum_le _ (pennerProduct_nonneg Γ)
    ((Finset.sum_nonneg fun i _ => pennerProduct_nonneg Γ i 0).trans (hP 0)) hP

/-- The same bound with the minus vertices first, by Theorem 2.17 (the dissertation's
Corollary 1.5): changing every sign keeps the spectral radius. -/
theorem radius_minus_plus [NeZero n] (ha : Alternating Γ)
    (hp : ∀ i j, Γ.graph.Adj i j → i < j → Γ.sign i = -1) {P : ℝ}
    (hP : ∀ j, ∑ i, pennerProduct Γ i j ≤ P) :
    ReflectionSystem.spectralRadius
      (ReflectionSystem.principalElement (toMixedSign Γ).toReflectionSystem) ≤ P := by
  let c : Γ.graph.Coloring Bool := SimpleGraph.Coloring.mk (fun i => decide (Γ.sign i = 1)) (by
    intro i j hij
    have := ha i j hij
    rcases Int.units_eq_one_or (Γ.sign i) with h | h <;>
      rcases Int.units_eq_one_or (Γ.sign j) with h' | h' <;> simp_all)
  have h1 : Alternating Γ.flip := fun i j hij h => ha i j hij (neg_injective h)
  have h2 : PlusFirst Γ.flip := fun i j hij hlt => by
    change -Γ.sign i = 1
    rw [hp i j hij hlt, neg_neg]
  have := radius_le_colSum Γ.flip h1 h2 (P := P) hP
  rwa [join_coxeterElement, ← Γ.theorem_2_17 c, ← join_coxeterElement] at this

end JoinedPapers
