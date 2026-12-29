/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HironakaCoxeter.Model

@[expose] public section

/-!
# Section 2: the statements about the matrices

Lemma 2.7, Propositions 2.6 and 2.8, the matrix parts of Proposition 2.12, Lemma 2.10 as a count,
Theorem 2.17 and Examples 2.3 and 2.4.
-/

open Matrix

namespace HironakaCoxeter

namespace SignedGraph

variable {n : ℕ} (Γ : SignedGraph n)

lemma isUnit_det_U (K : Type*) [Field K] : IsUnit (Γ.U K).det := by
  have h : (Γ.U K).IsUpperTriangular := fun i j hij => Γ.U_lower K hij
  rw [Matrix.det_of_isUpperTriangular h, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [U_diag]
  exact Γ.s_ne_zero K i

/-- **Lemma 2.7**, over any field: `f_1^{(c)} ⋯ f_n^{(c)} = -c U⁻¹ Uᵀ`. The paper takes `c ∈ ℂ∖0`;
`c = 0` is also fine. -/
theorem lemma_2_7 (K : Type*) [Field K] (c : K) :
    (List.ofFn (Γ.fMap K c)).prod = -(c • ((Γ.U K)⁻¹ * (Γ.U K)ᵀ)) := by
  have h := MixedSignCoxeter.ProductFormula.triangular_mul_prod (Γ.U K) c
    (fun i j hij => Γ.U_lower K hij) (fun i => by rw [U_diag]; exact Γ.s_ne_zero K i)
  rw [← fMap_eq_node] at h
  have h' := congrArg ((Γ.U K)⁻¹ * ·) h
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Γ.isUnit_det_U K)] using h'

/-- **Proposition 2.8**, second half: `ρ(σ_{Γ,s}) = U⁻¹ Uᵀ`. -/
theorem artinElement_eq : Γ.artinElement = (Γ.U ℝ)⁻¹ * (Γ.U ℝ)ᵀ := by
  rw [artinElement, ← funext Γ.fMap_neg_one, lemma_2_7]
  simp

/-- **Proposition 2.8**: `ω = -U⁻¹ Uᵀ` and `ρ(σ_{Γ,s}) = U⁻¹ Uᵀ`. The first half is Theorem 1.1
of the dissertation. -/
theorem proposition_2_8 : Γ.coxeterElement = -(Γ.U ℝ)⁻¹ * (Γ.U ℝ)ᵀ ∧
    Γ.artinElement = (Γ.U ℝ)⁻¹ * (Γ.U ℝ)ᵀ := by
  refine ⟨?_, Γ.artinElement_eq⟩
  rw [coxeterElement, ReflectionSystem.howlett_principalElement_eq_neg_inv_mul_transpose,
    howlettU_eq]

/-- **Proposition 2.6**: `ω = -ρ(σ_{Γ,s})`. -/
theorem proposition_2_6 : Γ.coxeterElement = -Γ.artinElement := by
  rw [Γ.proposition_2_8.1, Γ.artinElement_eq, Matrix.neg_mul]

end SignedGraph

/-- `-M` has the eigenvalues of `M` with the other sign. -/
lemma hasEigenC_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ}
    (h : MixedSignCoxeter.HasEigenC M μ) : MixedSignCoxeter.HasEigenC (-M) (-μ) := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v, hv, ?_⟩
  have : ((-M).map (↑) : Matrix (Fin n) (Fin n) ℂ) = -(M.map (↑)) := by ext; simp
  rw [this, Matrix.neg_mulVec, h, neg_smul]

lemma spectralRadius_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ReflectionSystem.spectralRadius (-M) = ReflectionSystem.spectralRadius M := by
  unfold ReflectionSystem.spectralRadius
  congr 1
  ext r
  constructor <;> rintro ⟨μ, h, rfl⟩ <;> refine ⟨-μ, ?_, by simp⟩
  · simpa using hasEigenC_neg h
  · exact hasEigenC_neg h

/-- Conjugate matrices have the same spectral radius. -/
lemma spectralRadius_conj {n : ℕ} (D M : Matrix (Fin n) (Fin n) ℝ) (hD : D * D = 1) :
    ReflectionSystem.spectralRadius (D * M * D) = ReflectionSystem.spectralRadius M := by
  have key : ∀ (N : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ), MixedSignCoxeter.HasEigenC N μ →
      MixedSignCoxeter.HasEigenC (D * N * D) μ := by
    rintro N μ ⟨v, hv, h⟩
    have hDC : (D.map (↑) : Matrix (Fin n) (Fin n) ℂ) * D.map (↑) = 1 := by
      have := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X.map (Complex.ofRealHom)) hD
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
      exact this
    refine ⟨(D.map (↑) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v, fun h0 => hv ?_, ?_⟩
    · have := congrArg ((D.map (↑) : Matrix (Fin n) (Fin n) ℂ) *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, hDC] using this
    · have hm : ((D * N * D).map (↑) : Matrix (Fin n) (Fin n) ℂ) =
          D.map (↑) * N.map (↑) * D.map (↑) := by
        have := (Matrix.map_mul (L := D * N) (M := D) (f := Complex.ofRealHom))
        have h2 := (Matrix.map_mul (L := D) (M := N) (f := Complex.ofRealHom))
        rw [h2] at this
        exact this
      rw [hm, Matrix.mulVec_mulVec, Matrix.mul_assoc _ _ (D.map _), hDC, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
  unfold ReflectionSystem.spectralRadius
  congr 1
  ext r
  constructor <;> rintro ⟨μ, h, rfl⟩ <;> refine ⟨μ, ?_, rfl⟩
  · have := key _ μ h
    rwa [show D * (D * M * D) * D = M by
      rw [show D * (D * M * D) * D = (D * D) * M * (D * D) by simp only [Matrix.mul_assoc], hD,
        Matrix.one_mul, Matrix.mul_one]] at this
  · exact key _ μ h

namespace SignedGraph

variable {n : ℕ} (Γ : SignedGraph n)

/-- **Proposition 2.12**, the equality of numbers: the spectral radius of `ρ(σ_{Γ,s})` is that of
the Coxeter element. That `ρ(σ_{Γ,s})` is the action on homology is not in Lean. -/
theorem proposition_2_12 : ReflectionSystem.spectralRadius Γ.artinElement =
    ReflectionSystem.spectralRadius Γ.coxeterElement := by
  rw [Γ.proposition_2_6, spectralRadius_neg]

open scoped Classical in
/-- The Euler characteristic as the proof of Lemma 2.10 counts it: annuli have Euler
characteristic `0`, and stage `i` glues on an annulus along one square for each earlier
neighbor. -/
noncomputable def eulerCharacteristic : ℤ :=
  -∑ i : Fin n, ((Finset.univ.filter fun j => j < i ∧ Γ.graph.Adj i j).card : ℤ)

open scoped Classical in
/-- **Lemma 2.10**, the count: `χ(S_Γ) = -|E|`. -/
theorem lemma_2_10 : Γ.eulerCharacteristic = -(Γ.graph.edgeFinset.card : ℤ) := by
  have h1 : ∑ i : Fin n, (Finset.univ.filter fun j => j < i ∧ Γ.graph.Adj i j).card =
      ∑ i : Fin n, (Finset.univ.filter fun j => i < j ∧ Γ.graph.Adj i j).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [Γ.graph.adj_comm]
  have h2 := Γ.graph.sum_degrees_eq_twice_card_edges
  have h3 : ∀ i, Γ.graph.degree i = (Finset.univ.filter fun j => j < i ∧ Γ.graph.Adj i j).card +
      (Finset.univ.filter fun j => i < j ∧ Γ.graph.Adj i j).card := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases lt_or_gt_of_ne h.ne with h' | h'
        · exact Or.inr ⟨h', h⟩
        · exact Or.inl ⟨h', h⟩
      · rintro (h | h) <;> exact h.2
    · rw [Finset.disjoint_filter]
      intro j _ h h'
      exact absurd h.1 (not_lt_of_gt h'.1)
  simp only [h3, Finset.sum_add_distrib, ← h1] at h2
  rw [eulerCharacteristic]
  have h4 : ∑ i : Fin n, (Finset.univ.filter fun j => j < i ∧ Γ.graph.Adj i j).card =
      Γ.graph.edgeFinset.card := by omega
  exact_mod_cast congrArg (fun k : ℕ => -(k : ℤ)) h4

/-- The graph with every sign changed, `(Γ, s̄)`. -/
def flip : SignedGraph n := ⟨Γ.graph, fun i => -Γ.sign i⟩

/-- `1` on one side of a two-coloring and `-1` on the other. -/
def side (c : Γ.graph.Coloring Bool) (i : Fin n) : ℝ := if c i then 1 else -1

lemma side_mul_self (c : Γ.graph.Coloring Bool) :
    diagonal (Γ.side c) * diagonal (Γ.side c) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; by_cases h : c i <;> simp [side, h]

/-- **Theorem 2.17**, the generators: one diagonal matrix conjugates each `s_i` to `s̄_i`. No
condition on the order of the vertices is needed. -/
theorem theorem_2_17_generators (c : Γ.graph.Coloring Bool) (i : Fin n) :
    ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B i =
      diagonal (Γ.side c) * ReflectionSystem.reflectionMatrix Γ.flip.coxeterSystem.B i *
        diagonal (Γ.side c) := by
  ext r j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, reflection_apply, reflection_apply]
  have hs : Γ.flip.s ℝ i = -Γ.s ℝ i := by simp [flip, s]
  have ha : Γ.flip.a ℝ i j = Γ.a ℝ i j := rfl
  have hsq : ∀ k, Γ.side c k * Γ.side c k = 1 := fun k => by by_cases h : c k <;> simp [side, h]
  rw [hs, ha]
  by_cases hij : i = j
  · by_cases hr : r = j
    · subst hr; simp only [hij, ite_true]; linear_combination hsq r
    · simp [hij, hr]
  · by_cases hr : r = i
    · subst hr
      by_cases hadj : Γ.graph.Adj r j
      · have hne := c.valid hadj
        have : Γ.side c r * Γ.side c j = -1 := by
          by_cases h1 : c r <;> by_cases h2 : c j <;> simp_all [side]
        simp only [hij, ite_false, ite_true, zero_add]
        linear_combination (Γ.s ℝ r * Γ.a ℝ r j) * this
      · simp [hij, a, hadj]
    · by_cases hrj : r = j
      · subst hrj; simp [hij, hr]; linear_combination -hsq r
      · simp [hij, hr, hrj]

/-- **Theorem 2.17**, the spectral radius. -/
theorem theorem_2_17 (c : Γ.graph.Coloring Bool) :
    ReflectionSystem.spectralRadius Γ.coxeterElement =
      ReflectionSystem.spectralRadius Γ.flip.coxeterElement := by
  have hD := Γ.side_mul_self c
  have key : ∀ l : List (Fin n), ReflectionSystem.wordProd Γ.coxeterSystem l =
      diagonal (Γ.side c) * ReflectionSystem.wordProd Γ.flip.coxeterSystem l *
        diagonal (Γ.side c) := by
    intro l
    induction l with
    | nil => simp [ReflectionSystem.wordProd, hD]
    | cons i l ih =>
      simp only [ReflectionSystem.wordProd, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih, Γ.theorem_2_17_generators c i]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal (Γ.side c)) (diagonal (Γ.side c)), hD, Matrix.one_mul]
  rw [coxeterElement, coxeterElement, ReflectionSystem.principalElement_eq_ofPerm_one,
    ReflectionSystem.principalElement_eq_ofPerm_one, ReflectionSystem.principalElementOfPerm,
    ReflectionSystem.principalElementOfPerm, key, spectralRadius_conj _ _ hD]

/-- The spectral radius `μ` of the adjacency matrix. -/
noncomputable def mu : ℝ := ReflectionSystem.spectralRadius (of fun i j => Γ.a ℝ i j)

/-- The bipartite eigenvalue `β_Γ`, the house of `x² - (2 - μ²) x + 1` (p. 17). -/
noncomputable def beta : ℝ :=
  sSup {r | ∃ z : ℂ, z ^ 2 - (2 - (Γ.mu : ℂ) ^ 2) * z + 1 = 0 ∧ r = ‖z‖}

/-- **Theorem 2.18**, stated and not proved: for the all-plus graph in bipartite order the spectral
radius is `1` if `|μ² - 2| ≤ 2` and `β_Γ` otherwise; in any order it is at least `β_Γ`. -/
def Theorem218 : Prop :=
  (∀ i, Γ.sign i = 1) →
    ((∃ c : Γ.graph.Coloring Bool, ∀ i j, c i = true → c j = false → i < j) →
      (|Γ.mu ^ 2 - 2| ≤ 2 → ReflectionSystem.spectralRadius Γ.coxeterElement = 1) ∧
      (2 < |Γ.mu ^ 2 - 2| → ReflectionSystem.spectralRadius Γ.coxeterElement = Γ.beta)) ∧
    Γ.beta ≤ ReflectionSystem.spectralRadius Γ.coxeterElement

/-- **Example 2.3**: adjacent vertices with different signs give a product of infinite order. -/
theorem example_2_3 {i j : Fin n} (hij : Γ.graph.Adj i j) (hs : Γ.sign i ≠ Γ.sign j) (k : ℕ)
    (hk : 1 ≤ k) : (ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B i *
      ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B j) ^ k ≠ 1 := by
  set P := ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B i *
    ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B j with hP
  set t := Γ.s ℝ i with ht
  have hne : i ≠ j := hij.ne
  have htj : Γ.s ℝ j = -t := by
    rcases Int.units_eq_one_or (Γ.sign i) with h | h <;>
      rcases Int.units_eq_one_or (Γ.sign j) with h' | h' <;> simp_all [s]
  have htt : t * t = 1 := Γ.s_mul_self ℝ i
  have hai : Γ.a ℝ i j = 1 := by simp [a, hij]
  have haj : Γ.a ℝ j i = 1 := by simp [a, hij.symm]
  have hcol : ∀ (q : Fin n) (v : Fin n → ℝ) (r : Fin n),
      (ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B q *ᵥ v) r =
        ∑ c, ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B q r c * v c := fun _ _ _ => rfl
  -- the two reflections on the plane of `v_i` and `v_j`
  have hi : ∀ x y : ℝ, ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B i *ᵥ
      (Pi.single i x + Pi.single j y) = Pi.single i (-x + t * y) + Pi.single j y := by
    intro x y
    ext r
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single, Matrix.mulVec_single]
    simp only [Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      reflection_apply, Pi.add_apply, Pi.single_apply, hne, hai, ite_true, ite_false]
    by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp_all
  have hj : ∀ x y : ℝ, ReflectionSystem.reflectionMatrix Γ.coxeterSystem.B j *ᵥ
      (Pi.single i x + Pi.single j y) = Pi.single i x + Pi.single j (-t * x - y) := by
    intro x y
    ext r
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single, Matrix.mulVec_single]
    simp only [Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      reflection_apply, Pi.add_apply, Pi.single_apply, hne.symm, haj, htj, ite_true, ite_false]
    by_cases h1 : r = i <;> by_cases h2 : r = j <;> simp_all
    ring
  have key : ∀ k : ℕ, ∃ x y : ℝ, (k : ℝ) + 1 ≤ x ∧ 0 ≤ y ∧ P ^ k *ᵥ Pi.single i 1 =
      Pi.single i ((-1) ^ k * x) + Pi.single j ((-1) ^ k * (t * y)) := by
    intro k
    induction k with
    | zero => exact ⟨1, 0, by simp, le_rfl, by rw [pow_zero, Matrix.one_mulVec]; simp⟩
    | succ k ih =>
      obtain ⟨x, y, hx, hy, h⟩ := ih
      refine ⟨2 * x + y, x + y, ?_, ?_, ?_⟩
      · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · rw [pow_succ', ← Matrix.mulVec_mulVec, h, hP, ← Matrix.mulVec_mulVec, hj, hi]
        congr 2
        · rw [pow_succ]; linear_combination (-(-1) ^ k * (x + y)) * htt
        · rw [pow_succ]; ring
  intro h
  obtain ⟨x, y, hx, -, hv⟩ := key k
  rw [h, Matrix.one_mulVec] at hv
  have h0 := congrFun hv i
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_apply, hne, ite_false, add_zero] at h0
  have h1 : |(-1 : ℝ) ^ k * x| = 1 := by rw [← h0]; simp
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [le_abs_self x]

end SignedGraph

/-! ### Example 2.4 -/

/-- The complete graph on three vertices with every sign `-1`. -/
def negativeTriangle : SignedGraph 3 := ⟨⊤, fun _ => -1⟩

/-- **Example 2.4**, first half: the form is negative definite, so the system is spherical. -/
theorem example_2_4_form (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    v ⬝ᵥ (negativeTriangle.coxeterSystem.B *ᵥ v) < 0 := by
  have h : v ⬝ᵥ (negativeTriangle.coxeterSystem.B *ᵥ v) =
      -(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + (v 0 + v 1 + v 2) ^ 2) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, SignedGraph.coxeterSystem,
      SignedGraph.U_apply, SignedGraph.s, SignedGraph.a, negativeTriangle]
    ring
  rw [h]
  have : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra hle
    apply hv
    have h0 := sq_nonneg (v 0)
    have h1 := sq_nonneg (v 1)
    have h2 := sq_nonneg (v 2)
    have e0 : v 0 = 0 := by nlinarith
    have e1 : v 1 = 0 := by nlinarith
    have e2 : v 2 = 0 := by nlinarith
    funext i
    fin_cases i <;> simp [e0, e1, e2]
  nlinarith [sq_nonneg (v 0 + v 1 + v 2)]

/-- The generators are the integer matrices of the dissertation's Remark 3.23. -/
lemma negativeTriangle_reflections :
    Set.range (ReflectionSystem.reflectionMatrix negativeTriangle.coxeterSystem.B) =
      (Int.castRingHom ℝ).mapMatrix ''
        {MixedSignCoxeter.s0Z', MixedSignCoxeter.s1Z', MixedSignCoxeter.s2Z'} := by
  have h : ∀ i, ReflectionSystem.reflectionMatrix negativeTriangle.coxeterSystem.B i =
      (Int.castRingHom ℝ).mapMatrix
        (![MixedSignCoxeter.s0Z', MixedSignCoxeter.s1Z', MixedSignCoxeter.s2Z'] i) := by
    intro i
    ext r j
    rw [SignedGraph.reflection_apply]
    fin_cases i <;> fin_cases r <;> fin_cases j <;>
      simp [SignedGraph.s, SignedGraph.a, negativeTriangle, MixedSignCoxeter.s0Z',
        MixedSignCoxeter.s1Z', MixedSignCoxeter.s2Z']
  ext M
  simp only [Set.mem_range, h, Fin.exists_fin_succ, Set.image_insert_eq, Set.image_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [eq_comm]

/-- **Example 2.4**, second half: the group generated by the three reflections is the symmetric
group on four letters. The isomorphism is the dissertation's Remark 3.23. -/
theorem example_2_4_group : Nonempty (Equiv.Perm (Fin 4) ≃* Submonoid.closure
    (Set.range (ReflectionSystem.reflectionMatrix negativeTriangle.coxeterSystem.B))) := by
  have hinj : Function.Injective
      ((Int.castRingHom ℝ).mapMatrix : Matrix (Fin 3) (Fin 3) ℤ →+* _).toMonoidHom := by
    intro M N h
    ext i j
    have := congrFun (congrFun h i) j
    simpa using this
  have e := MixedSignCoxeter.W_tildeAminus2Z.equivMapOfInjective _ hinj
  have hmap : MixedSignCoxeter.W_tildeAminus2Z.map
      ((Int.castRingHom ℝ).mapMatrix : Matrix (Fin 3) (Fin 3) ℤ →+* _).toMonoidHom =
      Submonoid.closure
        (Set.range (ReflectionSystem.reflectionMatrix negativeTriangle.coxeterSystem.B)) := by
    rw [MixedSignCoxeter.W_tildeAminus2Z, MonoidHom.map_mclosure, negativeTriangle_reflections]
    rfl
  exact ⟨(MixedSignCoxeter.remark_3_23_tildeAminus2_iso_S4.trans e).trans
    (MulEquiv.submonoidCongr hmap)⟩

/-- **Example 2.4**, the comparison: in the affine group of the all-plus triangle the product of the
three generators has infinite order (from the dissertation's library). -/
theorem example_2_4_affine (k : ℕ) (hk : 1 ≤ k) :
    (MixedSignCoxeter.sA2TildeZ 0 * MixedSignCoxeter.sA2TildeZ 1 *
      MixedSignCoxeter.sA2TildeZ 2) ^ k ≠ 1 := by
  intro h
  refine MixedSignCoxeter.tildeA2_infinite_order k hk ?_
  rw [mul_comm 2 k, pow_mul, h, one_pow]

end HironakaCoxeter
