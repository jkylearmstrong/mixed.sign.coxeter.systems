/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixedSignCoxeter.ComponentsAndTrees
public import MixedSignCoxeter.CyclesAndDeletion
public import MixedSignCoxeter.FiniteReduction
public import MixedSignCoxeter.Howlett
public import MixedSignCoxeter.RootPositivity
public import MixedSignCoxeter.TreeConjugacy

@[expose] public section

/-!
# Fidelity: the Lean definitions are the dissertation's definitions

`lake comparator` certifies that the library proves the statements in `Challenge.lean`. It
cannot say whether the *definitions* those statements use are the ones in
Johnathon Kyle Armstrong, *Principal Elements of Mixed-Sign Coxeter Systems* (FSU, 2012).
Where Lean encodes a definition differently from the printed text, this file states the printed
version and proves the two agree. `data/fidelity.yml` refers to these theorems.
-/

open Matrix

namespace ReflectionSystem

variable {n : ℕ}

/-! ### Definition 2.4: the reflection `s_v` in an arbitrary vector -/

/-- **Definition 2.4** as printed: `s_v(u) = u - (2 B(u, v) / B(v, v)) v`. -/
noncomputable def reflectAlong (B : Matrix (Fin n) (Fin n) ℝ) (v u : Fin n → ℝ) : Fin n → ℝ :=
  u - (2 * bilinForm B u v / bilinForm B v v) • v

/-- The four printed properties of `s_v` when `B(v, v) ≠ 0`: it is linear, negates `v`, fixes
`H_v` pointwise, and is an involution. -/
theorem definition_2_4_reflectAlong (S : ReflectionSystem n) (v : Fin n → ℝ)
    (hv : bilinForm S.B v v ≠ 0) :
    (∀ (a : ℝ) (x y : Fin n → ℝ),
      reflectAlong S.B v (a • x + y) = a • reflectAlong S.B v x + reflectAlong S.B v y) ∧
    reflectAlong S.B v v = -v ∧
    (∀ u ∈ orthHyperplane S.B v, reflectAlong S.B v u = u) ∧
    (∀ u, reflectAlong S.B v (reflectAlong S.B v u) = u) := by
  have hcomm : ∀ x y, bilinForm S.B x y = bilinForm S.B y x := fun x y => by
    simp only [bilinForm]
    rw [dotProduct_mulVec, ← mulVec_transpose, S.B_symm, dotProduct_comm]
  refine ⟨fun a x y => ?_, ?_, fun u hu => ?_, fun u => ?_⟩
  · ext i
    simp only [reflectAlong, bilinForm_add_left, bilinForm_smul_left, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · ext i
    simp only [reflectAlong, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    field_simp
    ring
  · have h0 : bilinForm S.B u v = 0 := by rw [hcomm]; exact hu
    simp [reflectAlong, h0]
  · ext i
    simp only [reflectAlong, sub_eq_add_neg, ← neg_smul, bilinForm_add_left, bilinForm_smul_left,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- The matrix `reflectionMatrix B i` acts as the printed `s_{e_i}` (Definition 2.4 at `v = e_i`,
Remark 2.7 and Definition 2.18). -/
theorem reflectionMatrix_mulVec_eq_reflectAlong (S : ReflectionSystem n) (i : Fin n)
    (u : Fin n → ℝ) :
    reflectionMatrix S.B i *ᵥ u = reflectAlong S.B (Pi.single i 1) u := by
  have h1 : bilinForm S.B u (Pi.single i 1) = (S.B *ᵥ u) i := by
    rw [bilinForm, dotProduct_mulVec, ← mulVec_transpose, S.B_symm]
    simp
  have h2 : bilinForm S.B (Pi.single i 1) (Pi.single i 1) = S.B i i := by
    simp [bilinForm]
  rw [reflectAlong, h1, h2]
  exact MixedSignCoxeter.RootPositivity.refl_mulVec S i u

/-! ### Definition 2.8: the group `𝒪` -/

/-- **Definition 2.8**: the matrices `SignedPerm.toMatrix` are exactly the matrices that are
orthogonal for the standard inner product and map `{±e₁, …, ±eₙ}` into itself. -/
theorem definition_2_8_signedPerm_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    (∃ P : SignedPerm n, P.toMatrix = M) ↔
      Mᵀ * M = 1 ∧ ∀ j, ∃ i, M *ᵥ Pi.single j 1 = Pi.single i 1 ∨
        M *ᵥ Pi.single j 1 = -Pi.single i 1 := by
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨P.toMatrix_transpose_mul_self, fun j => ⟨P.perm j, ?_⟩⟩
    cases h : P.neg j
    · left
      ext r
      simp [SignedPerm.toMatrix_apply, SignedPerm.signReal, h, Pi.single_apply]
    · right
      ext r
      by_cases hr : r = P.perm j <;>
        simp [SignedPerm.toMatrix_apply, SignedPerm.signReal, h, hr]
  · rintro ⟨hM, hj⟩
    choose σ hσ using hj
    have hdot : ∀ j k, (M *ᵥ Pi.single j 1) ⬝ᵥ (M *ᵥ Pi.single k 1) =
        if j = k then (1 : ℝ) else 0 := fun j k => by
      have := congrFun (congrFun hM j) k
      simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using this
    have hinj : Function.Injective σ := by
      intro j k hjk
      by_contra hne
      have h := hdot j k
      rw [ite_eq_right hne] at h
      rcases hσ j with h1 | h1 <;> rcases hσ k with h2 | h2 <;> rw [h1, h2, hjk] at h <;>
        simp at h
    classical
    refine ⟨⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj),
      fun j => decide (M *ᵥ Pi.single j 1 = -Pi.single (σ j) 1)⟩, ?_⟩
    ext r j
    have hcol : M r j = (M *ᵥ Pi.single j 1) r := by simp
    rw [SignedPerm.toMatrix_apply, hcol]
    by_cases hneg : M *ᵥ Pi.single j 1 = -Pi.single (σ j) 1
    · by_cases hr : r = σ j <;> simp [SignedPerm.signReal, hneg, hr]
    · have hpos := (hσ j).resolve_right hneg
      by_cases hr : r = σ j <;>
        simp only [SignedPerm.signReal, hneg, Equiv.ofBijective_apply] <;>
        simp [hpos, hr]

/-! ### Definition 2.10: `W` as a subgroup of `GLₙ(ℝ)` -/

/-- The generator `s_i` as an element of `GLₙ(ℝ)`. -/
noncomputable def reflectionGL (S : ReflectionSystem n) (i : Fin n) : GL (Fin n) ℝ :=
  ⟨reflectionMatrix S.B i, reflectionMatrix S.B i, reflectionMatrix_mul_self S i,
    reflectionMatrix_mul_self S i⟩

/-- **Definition 2.10**: `W_group S`, defined as a *monoid* closure, is the *subgroup* of
`GLₙ(ℝ)` generated by `S = {s₁, …, sₙ}`. -/
theorem definition_2_10_mem_W_group_iff (S : ReflectionSystem n) (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ W_group S ↔ ∃ g ∈ Subgroup.closure (Set.range S.reflectionGL), (g : Matrix _ _ ℝ) = M := by
  constructor
  · intro hM
    induction hM using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨S.reflectionGL i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
    | one => exact ⟨1, one_mem _, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a * b, mul_mem ha hb, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    induction hg using Subgroup.closure_induction'' with
    | one => exact one_mem _
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submonoid.subset_closure ⟨i, rfl⟩
    | inv_mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submonoid.subset_closure ⟨i, rfl⟩
    | mul x y _ _ hx hy => exact mul_mem hx hy

/-! ### Definition 2.16: reduced words -/

/-- **Definition 2.16**: a word is reduced (no shorter word has the same product) iff its
number of letters is the length `l(w)`. -/
theorem definition_2_16_isReducedWord_iff (S : ReflectionSystem n) (w : List (Fin n)) :
    MixedSignCoxeter.IsReducedWord S w ↔ w.length = MixedSignCoxeter.RootPositivity.len S (S.wordProd w) := by
  constructor
  · exact fun h => (MixedSignCoxeter.RootPositivity.len_of_isReduced S h).symm
  · intro h u hu heq
    have := MixedSignCoxeter.RootPositivity.len_le S u
    rw [← heq] at this
    omega

/-! ### Definitions 2.23–2.25 and Remark 2.26: weighted reflection diagrams -/

/-- **Definition 2.23** as printed: `n` nodes with weights and symmetric edge weights, where
`edge i j = 0` means there is no edge. (There are no loops, so `edge i i = 0`.) -/
structure ReflectionDiagram (n : ℕ) where
  /-- the weight of a node -/
  node : Fin n → ℝ
  /-- the weight of an edge, `0` if there is none -/
  edge : Fin n → Fin n → ℝ
  edge_symm : ∀ i j, edge i j = edge j i
  edge_self : ∀ i, edge i i = 0

/-- **Definitions 2.24, 2.25 and Remark 2.26**: `Γ ↦ B(Γ)` and `B ↦ Γ(B)` are mutually inverse,
so a reflection diagram is the same thing as a symmetric matrix. -/
def diagramEquivSymm : ReflectionDiagram n ≃ {B : Matrix (Fin n) (Fin n) ℝ // B.IsSymm} where
  toFun Γ := ⟨Matrix.of fun i j => if i = j then Γ.node i else Γ.edge i j, by
    ext i j
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h, Γ.edge_symm j i]⟩
  invFun B :=
    { node := fun i => B.1 i i
      edge := fun i j => if i = j then 0 else B.1 i j
      edge_symm := fun i j => by
        by_cases h : i = j
        · simp [h]
        · simp [h, Ne.symm h, B.2.apply i j]
      edge_self := fun i => by simp }
  left_inv Γ := by
    obtain ⟨node, edge, _, edge_self⟩ := Γ
    simp only [ReflectionDiagram.mk.injEq]
    constructor
    · ext i
      simp
    · ext i j
      by_cases h : i = j
      · subst h; simp [edge_self]
      · simp [h]
  right_inv B := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]

/-- **Remark 2.26**: `Γ(B(Γ)) = Γ` and `B(Γ(B)) = B`. -/
theorem remark_2_26 :
    (∀ Γ : ReflectionDiagram n, diagramEquivSymm.symm (diagramEquivSymm Γ) = Γ) ∧
      ∀ B : {B : Matrix (Fin n) (Fin n) ℝ // B.IsSymm},
        diagramEquivSymm (diagramEquivSymm.symm B) = B :=
  ⟨diagramEquivSymm.symm_apply_apply, diagramEquivSymm.apply_symm_apply⟩

/-! ### Definition 2.29 and Lemma 2.32: conjugate reflection systems -/

/-- **Definition 2.29** (the condition on forms): `B₂ = ± Pᵀ B₁ P` for some `P ∈ 𝒪`. -/
def AreConjugate (S₁ S₂ : ReflectionSystem n) : Prop :=
  ∃ P : SignedPerm n, S₂.B = P.toMatrixᵀ * S₁.B * P.toMatrix ∨
    S₂.B = -(P.toMatrixᵀ * S₁.B * P.toMatrix)

/-- **Lemma 2.32**: if `B₂ = ± Pᵀ B₁ P` then also `S₂ = Pᵀ S₁ P` and `W₂ = Pᵀ W₁ P`, so the
condition on forms implies the other two conditions of Definition 2.29. -/
theorem lemma_2_32_areConjugate (S₁ S₂ : ReflectionSystem n) (P : SignedPerm n)
    (h : S₂.B = P.toMatrixᵀ * S₁.B * P.toMatrix ∨
      S₂.B = -(P.toMatrixᵀ * S₁.B * P.toMatrix)) :
    S₂.generatingReflections =
        (fun M => P.toMatrixᵀ * M * P.toMatrix) '' S₁.generatingReflections ∧
      (S₂.W_group : Set (Matrix (Fin n) (Fin n) ℝ)) =
        (fun M => P.toMatrixᵀ * M * P.toMatrix) '' S₁.W_group := by
  have hrefl : ∀ j, P.toMatrixᵀ * reflectionMatrix S₁.B (P.perm j) * P.toMatrix =
      reflectionMatrix S₂.B j := fun j => by
    rcases h with h | h
    · exact conjugate_reflections_of_form _ _ P h j
    · exact conjugate_reflections_of_neg_form _ _ P h j
  have hgen : S₂.generatingReflections =
      (fun M => P.toMatrixᵀ * M * P.toMatrix) '' S₁.generatingReflections := by
    ext M
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨P.perm j, rfl⟩, hrefl j⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨P.perm.symm i, ?_⟩
      rw [← hrefl, Equiv.apply_symm_apply]
  refine ⟨hgen, ?_⟩
  have h1 := P.toMatrix_transpose_mul_self
  have h2 := signedPerm_toMatrix_mul_transpose P
  let φ : Matrix (Fin n) (Fin n) ℝ →* Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun M => P.toMatrixᵀ * M * P.toMatrix
      map_one' := by simp [h1]
      map_mul' := fun x y => by
        calc P.toMatrixᵀ * (x * y) * P.toMatrix
            = P.toMatrixᵀ * x * 1 * y * P.toMatrix := by simp [Matrix.mul_assoc]
          _ = _ := by rw [← h2]; simp only [Matrix.mul_assoc] }
  have hW : S₂.W_group = S₁.W_group.map φ := by
    rw [W_group, W_group, MonoidHom.map_mclosure, hgen]
    rfl
  rw [hW]
  rfl

/-! ### Definition 2.44: irreducible systems -/

/-- **Definition 2.44**: `IsConnected` is connectedness of the reflection diagram. -/
theorem definition_2_44_isConnected_iff (S : ReflectionSystem n) (hn : 0 < n) :
    S.IsConnected ↔ S.diagram.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.connected_iff, IsConnected]
  refine ⟨fun h => ⟨fun i j => ?_, this⟩, fun h i j => ?_⟩
  · induction h i j with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      by_cases hb : b = c
      · exact hb ▸ ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hb, hbc⟩)
  · obtain ⟨p⟩ := h.1 i j
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons hadj _ ih => exact Relation.ReflTransGen.head hadj.2 ih

/-! ### Proposition 2.45 and Corollary 2.46: `W(Γ_c)` as the group of the diagram `Γ_c` -/

/-- The reflection system of the subdiagram on the nodes `f 0, f 1, …`. -/
def restrict {m : ℕ} (S : ReflectionSystem n) (f : Fin m → Fin n) : ReflectionSystem m where
  B := S.B.submatrix f f
  B_symm := by ext i j; exact S.B_symm.apply (f i) (f j)
  B_diag_ne_zero i := S.B_diag_ne_zero (f i)

/-- **Corollary 2.46**, the factor groups: `W_component S comp c`, a group of `n × n` matrices,
is isomorphic to the reflection group `W(Γ_c)` of the subdiagram `Γ_c` itself. Here `f`
enumerates the nodes of the component `c`. -/
theorem corollary_2_46_component {m k : ℕ} (S : ReflectionSystem n) (comp : Fin n → Fin k)
    (hsep : ∀ i j : Fin n, comp i ≠ comp j → S.B i j = 0) (c : Fin k)
    (f : Fin m → Fin n) (hf : Function.Injective f) (hrange : ∀ i, comp i = c ↔ ∃ a, f a = i) :
    Nonempty (W_component S comp c ≃* W_group (S.restrict f)) := by
  -- restriction to the block of the component is multiplicative on `W_component`
  have hzero : ∀ M ∈ W_component S comp c, ∀ a j, comp j ≠ c → M (f a) j = 0 := by
    intro M hM a j hj
    have h := congrFun (k_component_fixes_other S comp hsep c hM hj) (f a)
    have hne : f a ≠ j := fun h => hj (h ▸ (hrange _).mpr ⟨a, rfl⟩)
    simpa [Pi.single_apply, hne] using h
  have hrow : ∀ M ∈ W_component S comp c, ∀ i j, comp i ≠ c →
      M i j = if i = j then 1 else 0 := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i₀, hi₀, rfl⟩ := hx
      intro i j hi
      have : i ≠ i₀ := fun h => hi (h ▸ hi₀)
      simp [reflectionMatrix_apply, this]
    | one => intro i j _; simp [Matrix.one_apply]
    | mul x y _ _ hx hy =>
      intro i j hi
      simp [Matrix.mul_apply, hx i _ hi, hy i j hi]
  let ψ : W_component S comp c →* Matrix (Fin m) (Fin m) ℝ :=
    { toFun := fun M => M.1.submatrix f f
      map_one' := by
        ext a b
        simp [Matrix.one_apply, hf.eq_iff]
      map_mul' := fun x y => by
        ext a b
        simp only [Submonoid.coe_mul, submatrix_apply, Matrix.mul_apply]
        symm
        refine Finset.sum_of_injOn f (hf.injOn) (fun _ _ => Finset.mem_univ _) ?_ (fun _ _ => rfl)
        intro j _ hj
        have : comp j ≠ c := fun h => by
          obtain ⟨a', rfl⟩ := (hrange j).mp h
          exact hj ⟨a', by simp, rfl⟩
        rw [hzero x.1 x.2 a j this, zero_mul] }
  have hψgen : ∀ a, ψ ⟨reflectionMatrix S.B (f a),
      Submonoid.subset_closure ⟨f a, (hrange _).mpr ⟨a, rfl⟩, rfl⟩⟩ =
        reflectionMatrix (S.restrict f).B a := by
    intro a
    ext r s
    simp [ψ, reflectionMatrix_apply, restrict, hf.eq_iff]
  have hinj : Function.Injective ψ := by
    intro x y hxy
    apply Subtype.ext
    ext i j
    by_cases hi : comp i = c
    · obtain ⟨a, rfl⟩ := (hrange i).mp hi
      by_cases hj : comp j = c
      · obtain ⟨b, rfl⟩ := (hrange j).mp hj
        exact congrFun (congrFun hxy a) b
      · rw [hzero x.1 x.2 a j hj, hzero y.1 y.2 a j hj]
    · rw [hrow x.1 x.2 i j hi, hrow y.1 y.2 i j hi]
  have hrangeψ : MonoidHom.mrange ψ = W_group (S.restrict f) := by
    apply le_antisymm
    · rintro _ ⟨⟨M, hM⟩, rfl⟩
      induction hM using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        obtain ⟨a, rfl⟩ := (hrange i).mp hi
        rw [hψgen a]
        exact Submonoid.subset_closure ⟨a, rfl⟩
      | one =>
        have : ψ ⟨1, one_mem _⟩ = 1 := map_one ψ
        rw [this]; exact one_mem _
      | mul x y hx hy ihx ihy =>
        have : ψ ⟨x * y, mul_mem hx hy⟩ = ψ ⟨x, hx⟩ * ψ ⟨y, hy⟩ := map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩
        rw [this]; exact mul_mem ihx ihy
    · rw [W_group, Submonoid.closure_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨_, hψgen a⟩
  exact ⟨(MulEquiv.ofBijective ψ.mrangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), ψ.mrangeRestrict_surjective⟩).trans
    (MulEquiv.submonoidCongr hrangeψ)⟩

/-! ### Definition 2.53: principal elements -/

/-- **Definition 2.53**: a principal word (every node exactly once) is `σ(1) σ(2) ⋯ σ(n)` for a
permutation `σ`, so `principalElements S` is the set of products along principal words. -/
theorem definition_2_53_isPrincipalWord_iff (w : List (Fin n)) :
    IsPrincipalWord w ↔ ∃ σ : Equiv.Perm (Fin n), w = (List.finRange n).map σ := by
  constructor
  · rintro ⟨hnd, hmem⟩
    have hlen : w.length = n := by
      have := (List.toFinset_card_of_nodup hnd).symm
      rw [this, Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hmem i)),
        Finset.card_univ, Fintype.card_fin]
    let g : Fin n → Fin n := fun i => w.get (i.cast hlen.symm)
    have hg : Function.Injective g := fun i j h => by
      have := (List.nodup_iff_injective_get.mp hnd) h
      simpa [Fin.ext_iff] using this
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_⟩
    apply List.ext_get
    · simp [hlen]
    · intro i h1 h2
      simp [g]
  · rintro ⟨σ, rfl⟩
    exact ⟨(List.nodup_finRange n).map σ.injective,
      fun i => List.mem_map.mpr ⟨σ.symm i, List.mem_finRange _, by simp⟩⟩

private lemma prefixProd_eq (S : ReflectionSystem n) :
    ∀ k ≤ n, prefixProd S.B k = wordProd S ((List.finRange n).take k) := by
  intro k
  induction k with
  | zero => intro _; simp [prefixProd, wordProd]
  | succ k ih =>
    intro hk
    have hk' : k < n := hk
    rw [List.take_add_one, wordProd, List.map_append, List.prod_append, ← wordProd,
      ← ih (by omega)]
    simp [prefixProd, hk']

/-- `principalElement S` of Theorem 1.1 is the principal element of the identity permutation. -/
theorem principalElement_eq_ofPerm_one (S : ReflectionSystem n) :
    S.principalElement = principalElementOfPerm S 1 := by
  rw [principalElement, prefixProd_eq S n le_rfl, principalElementOfPerm]
  congr 1
  rw [List.take_of_length_le (by simp)]
  simp

/-! ### Proposition 3.32: conjugacy inside `W` -/

/-- **Proposition 3.32**: two bipartite principal elements of a bipartite ordering, with the
parts taken in either order, are conjugate by an element of `W`. -/
theorem proposition_3_32_conjInW (G : BipartiteReflectionSystem n)
    {a₁ a₂ b₁ b₂ : List (Fin n)} (ha : a₁.Perm a₂) (hb : b₁.Perm b₂)
    (ha_part : ∀ i ∈ a₁, G.part i = true) (hb_part : ∀ i ∈ b₁, G.part i = false) :
    G.ConjInW (wordProd G.toReflectionSystem (a₁ ++ b₁))
        (wordProd G.toReflectionSystem (a₂ ++ b₂)) ∧
      G.ConjInW (wordProd G.toReflectionSystem (a₁ ++ b₁))
        (wordProd G.toReflectionSystem (b₂ ++ a₂)) := by
  have hA := bipartite_wordProd_perm G true ha ha_part
  have hB := bipartite_wordProd_perm G false hb hb_part
  constructor
  · rw [wordProd_append, wordProd_append, hA, hB]
    exact ConjInW.refl _ _
  · refine ⟨b₁, ?_⟩
    rw [wordProd_append, wordProd_append, ← hA, ← hB, Matrix.mul_assoc]

/-! ### Proposition 3.19: `W` is a quotient of a classical Coxeter group -/

/-- **Proposition 3.19**: the homomorphism from the universal Coxeter group maps *onto* `W`. -/
theorem proposition_3_19_quotient (S : ReflectionSystem n) :
    ∃ φ : (MixedSignCoxeter.freeCoxeterMatrix n).Group →* S.W_group, Function.Surjective φ := by
  have hr : MonoidHom.mrange (MixedSignCoxeter.freeCoxeterQuotient S) = S.W_group := by
    rw [MonoidHom.mrange_eq_map,
      ← (MixedSignCoxeter.freeCoxeterMatrix n).toCoxeterSystem.submonoid_closure_range_simple,
      MonoidHom.map_mclosure, W_group, generatingReflections]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => MixedSignCoxeter.freeCoxeterQuotient_simple S i)
  exact ⟨(MulEquiv.submonoidCongr hr).toMonoidHom.comp (MonoidHom.mrangeRestrict _),
    (MulEquiv.submonoidCongr hr).surjective.comp (MonoidHom.mrangeRestrict_surjective _)⟩

end ReflectionSystem

namespace MixedSignCoxeter

variable {n : ℕ}

/-! ### Definitions 3.1, 3.2 and 3.4: mixed-sign and classical Coxeter systems -/

/-- **Definition 3.1** as printed: `B(e_i, e_i) = ± 2`, and for `i ≠ j` either
`B(e_i, e_j) = -2 cos(π / m)` with `m ∈ {2, 3, …}` or (`m = ∞`) `B(e_i, e_j) = -2`. -/
def IsMixedSignCoxeterSystem (S : ReflectionSystem n) : Prop :=
  (∀ i, S.B i i = 2 ∨ S.B i i = -2) ∧ ∀ i j, i ≠ j →
    (∃ m : ℕ, 2 ≤ m ∧ S.B i j = -2 * Real.cos (Real.pi / m)) ∨ S.B i j = -2

private lemma exists_graph (S : ReflectionSystem n) (h : IsMixedSignCoxeterSystem S) :
    ∃ Γ : MixedSignCoxeterGraph n, Γ.toReflectionSystem = S := by
  classical
  have hw : ∀ i j, ∃ m : Option ℕ, (∀ k, m = some k → 2 ≤ k) ∧
      (i ≠ j → edgeEntry m = S.B i j) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨none, by simp, fun h => absurd hij h⟩
    · rcases h.2 i j hij with ⟨m, hm, hB⟩ | hB
      · exact ⟨some m, by rintro k ⟨⟩; exact hm, fun _ => hB.symm⟩
      · exact ⟨none, by simp, fun _ => hB.symm⟩
  choose w hw2 hwB using hw
  -- choose the label from the ordered pair, so that it is symmetric
  refine ⟨{ sign := fun i => if S.B i i = 2 then Sign.pos else Sign.neg
            weight := fun i j => w (min i j) (max i j)
            weight_symm := fun i j => by rw [min_comm, max_comm]
            weight_ge_two := fun i j m hm => hw2 _ _ m hm }, ?_⟩
  have hB : ∀ i j, i ≠ j → edgeEntry (w (min i j) (max i j)) = S.B i j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hwB i j hij
    · rw [min_eq_right hlt.le, max_eq_left hlt.le, hwB j i hij.symm]
      exact S.B_symm.apply i j
  obtain ⟨B, hs, hd⟩ := S
  simp only [MixedSignCoxeterGraph.toReflectionSystem, ReflectionSystem.mk.injEq]
  ext i j
  by_cases hij : i = j
  · subst hij
    rcases h.1 i with h2 | h2 <;> simp only at h2 <;>
      norm_num [MixedSignCoxeterGraph.toBilinearForm, Sign.toReal, h2]
  · simp only [MixedSignCoxeterGraph.toBilinearForm, Matrix.of_apply, hij, ↓reduceIte]
    exact hB i j hij

/-- **Definitions 3.1 and 3.2**: the reflection systems of the graphs `MixedSignCoxeterGraph n`
are exactly the mixed-sign Coxeter systems as printed. -/
theorem definition_3_1_iff (S : ReflectionSystem n) :
    (∃ Γ : MixedSignCoxeterGraph n, Γ.toReflectionSystem = S) ↔ IsMixedSignCoxeterSystem S := by
  refine ⟨?_, exists_graph S⟩
  rintro ⟨Γ, rfl⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · cases h : Γ.sign i <;>
      simp [MixedSignCoxeterGraph.toReflectionSystem, MixedSignCoxeterGraph.toBilinearForm, h,
        Sign.toReal]
  · simp only [MixedSignCoxeterGraph.toReflectionSystem, MixedSignCoxeterGraph.toBilinearForm,
      Matrix.of_apply, hij, ↓reduceIte]
    rcases h : Γ.weight i j with _ | m
    · exact Or.inr rfl
    · exact Or.inl ⟨m, Γ.weight_ge_two i j m h, rfl⟩

/-- **Definition 3.4 and Proposition 3.5**: the systems of all-positive graphs are exactly the
mixed-sign Coxeter systems with every `B(e_i, e_i) = 2`, the classical Coxeter systems as
printed. -/
theorem definition_3_4_iff (S : ReflectionSystem n) :
    (∃ Γ : MixedSignCoxeterGraph n, Γ.IsClassical ∧ Γ.toReflectionSystem = S) ↔
      IsMixedSignCoxeterSystem S ∧ ∀ i, S.B i i = 2 := by
  constructor
  · rintro ⟨Γ, hΓ, rfl⟩
    exact ⟨(definition_3_1_iff _).mp ⟨Γ, rfl⟩, (proposition_3_5_classical_form Γ hΓ).1⟩
  · rintro ⟨h, h2⟩
    obtain ⟨Γ, rfl⟩ := (definition_3_1_iff S).mpr h
    refine ⟨Γ, fun i => ?_, rfl⟩
    have := h2 i
    cases hs : Γ.sign i
    · rfl
    · norm_num [MixedSignCoxeterGraph.toReflectionSystem, MixedSignCoxeterGraph.toBilinearForm,
        hs, Sign.toReal] at this

/-! ### Remark 3.20 and Definition 3.24: the cycles `Ãₙ` and `Ã₋ₙ` -/

/-- **Definition 3.24**: the cycle on `m` nodes, all of sign `s`, with every edge labelled `3`.
`Ãₙ` is `cycleGraph .pos (n + 1)` and `Ã₋ₙ` is `cycleGraph .neg (n + 1)`. -/
def cycleGraph (s : Sign) (m : ℕ) [NeZero m] : MixedSignCoxeterGraph m where
  sign _ := s
  weight i j := if j = i + 1 ∨ i = j + 1 then some 3 else some 2
  weight_symm i j := by simp only [or_comm]
  weight_ge_two i j k h := by split_ifs at h <;> cases h <;> omega

/-- **Definition 3.24**: for `m ≥ 3` nodes the matrices `cyclePosForm` and `cycleNegForm` used in
Theorem 1.6 are the forms of the printed graphs `Ãₘ₋₁` and `Ã₋₍ₘ₋₁₎`. -/
theorem definition_3_24_cycle_forms (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    (cycleGraph Sign.pos m).toBilinearForm = cyclePosForm m ∧
      (cycleGraph Sign.neg m).toBilinearForm = cycleNegForm m := by
  have hne : ∀ i : Fin m, i ≠ i + 1 := fun i h => by
    have h1 := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one'] at h1
    have := i.isLt
    have h2 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h2] at h1
    by_cases hi : i.val + 1 = m
    · rw [hi, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hne2 : ∀ i j : Fin m, j = i + 1 → i ≠ j + 1 := fun i j h h' => by
    subst h
    have h1 := congrArg Fin.val h'
    rw [Fin.val_add, Fin.val_add, Fin.val_one'] at h1
    have := i.isLt
    have h2 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h2, Nat.mod_add_mod] at h1
    by_cases hi : i.val + 1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  constructor <;> ext i j <;> by_cases hij : i = j
  all_goals
    simp only [cycleGraph, MixedSignCoxeterGraph.toBilinearForm, cyclePosForm, cycleNegForm,
      Matrix.of_apply]
  · subst hij; simp [hne i, Sign.toReal]
  · by_cases h1 : j = i + 1
    · simp [h1, h1 ▸ hne2 i j h1, hne i, edgeEntry, Real.cos_pi_div_three]
    · by_cases h2 : i = j + 1
      · have h3 : ¬ j = j + 1 + 1 := h2 ▸ h1
        simp [h2, h3, edgeEntry, Real.cos_pi_div_three, Ne.symm (hne j)]
      · simp [hij, h1, h2, edgeEntry, Real.cos_pi_div_two]
  · subst hij; simp [hne i, Sign.toReal]
  · by_cases h1 : j = i + 1
    · simp [h1, h1 ▸ hne2 i j h1, hne i, edgeEntry, Real.cos_pi_div_three]
    · by_cases h2 : i = j + 1
      · have h3 : ¬ j = j + 1 + 1 := h2 ▸ h1
        simp [h2, h3, edgeEntry, Real.cos_pi_div_three, Ne.symm (hne j)]
      · simp [hij, h1, h2, edgeEntry, Real.cos_pi_div_two]

end MixedSignCoxeter
