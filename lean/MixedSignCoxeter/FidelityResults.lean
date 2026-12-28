/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixedSignCoxeter.Fidelity
public import MixedSignCoxeter.ParabolicTransfer
public import MixedSignCoxeter.PrincipalSpectra
public import MixedSignCoxeter.RankTwoGroups
public import MixedSignCoxeter.GraphGrowth

@[expose] public section

/-!
# Fidelity: results stated as the dissertation prints them

Some statements of Johnathon Kyle Armstrong, *Principal Elements of Mixed-Sign Coxeter Systems*
(FSU, 2012) were covered in the library only through a key step, or for a special case. This
file proves them in the printed form, or in a corrected form where the printed one is false.
`data/fidelity.yml` refers to these theorems.

* Definition 2.65: the remark that every principal polynomial is reciprocal.
* Example 2.36: the printed 4-generator system is not a presentation of `D₈`; its group is
  infinite.
* Proposition 3.12: the lengths of the words `w_p`, and infinitely many non-positive roots.
* Lemmas 3.14 and 3.17: `W(A₂(+,-)[m])` is infinite dihedral, and the order of `s_i s_j` in any
  rank. For `δ_i δ_j = -1` the printed lemma needs `m(i, j) ≠ 2`.
* Remark 3.15 and Example 3.29: the signatures `(1, 1, 0)` and `(2, 1, 0)`.
* Example 3.16: the formula for `s₂ (s₁ s₂)^k`, whose printed form lacks the factor `(-1)^k`.
* Remark 3.23 and Lemma 3.25 for the groups `W_group` of the graphs.
* Example 3.29 and Remark 3.30 for the minimum `Λ(Γ)` over all principal elements.
* Theorems 1.7 and 3.34 with the bipartition of Example 3.33.
-/

open Matrix

namespace ReflectionSystem

variable {n : ℕ}

/-! ### `Λ(Γ)` for acyclic diagrams -/

private lemma hasEigenC_of_conjInW {S : ReflectionSystem n} {a b : Matrix (Fin n) (Fin n) ℝ}
    (h : S.ConjInW a b) {μ : ℂ} (hμ : MixedSignCoxeter.HasEigenC a μ) :
    MixedSignCoxeter.HasEigenC b μ := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨v, hv, hav⟩ := hμ
  have hinv := wordProd_reverse_mul S c
  let F : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have hinv' : F (wordProd S c.reverse) * F (wordProd S c) = 1 := by
    rw [← map_mul, hinv, map_one]
  refine ⟨F (wordProd S c) *ᵥ v, fun h0 => hv ?_, ?_⟩
  · have := congrArg (F (wordProd S c.reverse) *ᵥ ·) h0
    simpa [mulVec_mulVec, hinv'] using this
  · change F b *ᵥ (F (wordProd S c) *ᵥ v) = μ • (F (wordProd S c) *ᵥ v)
    have hav' : F a *ᵥ v = μ • v := hav
    rw [mulVec_mulVec, ← map_mul, ← hc, map_mul, ← mulVec_mulVec, hav', mulVec_smul]

/-- Elements conjugate in `W` have the same spectral radius. -/
theorem spectralRadius_eq_of_conjInW {S : ReflectionSystem n}
    {a b : Matrix (Fin n) (Fin n) ℝ} (h : S.ConjInW a b) :
    spectralRadius a = spectralRadius b := by
  unfold spectralRadius
  congr 1
  ext r
  exact ⟨fun ⟨μ, hμ, hr⟩ => ⟨μ, hasEigenC_of_conjInW h hμ, hr⟩,
    fun ⟨μ, hμ, hr⟩ => ⟨μ, hasEigenC_of_conjInW h.symm hμ, hr⟩⟩

/-- On an acyclic diagram all principal elements are conjugate (Theorem 2.58), so `Λ(Γ)` is the
spectral radius of any one of them. -/
theorem minPrincipalSpectralRadius_of_isAcyclic (S : ReflectionSystem n)
    (hG : S.diagram.IsAcyclic) {w : List (Fin n)} (hw : IsPrincipalWord w) :
    minPrincipalSpectralRadius S = spectralRadius (wordProd S w) := by
  obtain ⟨σ, hσ⟩ := exists_principal_eq_minPrincipalSpectralRadius S
  rw [← hσ]
  exact spectralRadius_eq_of_conjInW (theorem_2_58_principal_conj_of_isAcyclic S hG
    ((definition_2_53_isPrincipalWord_iff _).mpr ⟨σ, rfl⟩) hw)

/-! ### Definition 2.65: principal polynomials are reciprocal -/

/-- **Remark in Definition 2.65**: every principal polynomial is reciprocal (palindromic,
Definition 2.64), because `det(1 - x w)` and `det(x - w)` are both `det(U)⁻¹ det(x U + Uᵀ)`. -/
theorem definition_2_65_principal_reciprocal (S : ReflectionSystem n) :
    IsPalindromic (principalElement S).charpoly n := by
  have hdeg : (principalElement S).charpoly.natDegree = n := by
    simp
  have hrev : (principalElement S).charpolyRev = (principalElement S).charpoly := by
    refine Polynomial.funext fun x => ?_
    have hU := howlettU_det_ne_zero S
    have h1 : howlettU S.B * (1 - x • principalElement S) =
        (x • howlettU S.B + (howlettU S.B)ᵀ)ᵀ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, howlett_U_mul_principalElement,
        transpose_add, transpose_smul, transpose_transpose, smul_neg, sub_neg_eq_add, add_comm]
    have h2 := congrArg det h1
    rw [det_mul, det_transpose] at h2
    have h3 := principal_charpoly_eq S x
    rw [← h2, inv_mul_cancel_left₀ hU] at h3
    rw [eval_charpoly, Matrix.scalar_apply, ← smul_one_eq_diagonal, h3, charpolyRev,
      ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j
    · simp [h, one_apply]; ring
    · simp [h, one_apply]; ring
  rw [isPalindromic_iff_reverse_eq _ hdeg, reverse_charpoly, hrev]

end ReflectionSystem

namespace MixedSignCoxeter

open ReflectionSystem RootPositivity

variable {n : ℕ}

/-! ### Example 2.36 -/

/-- The printed matrix `B₂` of Example 2.36: a 4-cycle of positive nodes with every label `4`. -/
noncomputable def example236Graph : MixedSignCoxeterGraph 4 where
  sign _ := Sign.pos
  weight i j := if c4Adj i j then some 4 else some 2
  weight_symm i j := by revert i j; decide
  weight_ge_two i j k h := by split_ifs at h <;> cases h <;> omega

/-- **Example 2.36, erratum**: the printed 4-generator Coxeter system `(D₈, S₂, B₂)` is not a
presentation of the group `D₈` of the square. Its form is indefinite, so its group is
infinite. -/
theorem example_2_36_B2_infinite :
    example236Graph.toBilinearForm =
        !![2, -√2, 0, -√2; -√2, 2, -√2, 0; 0, -√2, 2, -√2; -√2, 0, -√2, 2] ∧
      ¬ Finite example236Graph.toReflectionSystem.W_group := by
  have hB : example236Graph.toBilinearForm =
      !![2, -√2, 0, -√2; -√2, 2, -√2, 0; 0, -√2, 2, -√2; -√2, 0, -√2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example236Graph, MixedSignCoxeterGraph.toBilinearForm, c4Adj, edgeEntry, Sign.toReal,
        Real.cos_pi_div_four] <;> ring
  refine ⟨hB, fun hfin => ?_⟩
  have hs : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hB' : example236Graph.toReflectionSystem.B =
      !![2, -√2, 0, -√2; -√2, 2, -√2, 0; 0, -√2, 2, -√2; -√2, 0, -√2, 2] := hB
  have hs0 : √2 ≠ 0 := by positivity
  have hstep : ∀ i j : Fin 4, c4Adj i j = true →
      example236Graph.toReflectionSystem.B i j ≠ 0 := by
    intro i j
    rw [hB']
    fin_cases i <;> fin_cases j <;> simp [c4Adj]
  have hconn : example236Graph.toReflectionSystem.IsConnected := by
    have hpath : ∀ i j : Fin 4, i = j ∨ c4Adj i j = true ∨
        ∃ k, c4Adj i k = true ∧ c4Adj k j = true := by decide
    intro i j
    rcases hpath i j with rfl | h | ⟨k, h1, h2⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (hstep _ _ h)
    · exact Relation.ReflTransGen.head (hstep _ _ h1) (Relation.ReflTransGen.single (hstep _ _ h2))
  rcases finite_connected_isDefinite _ (by norm_num) hconn hfin with h | h
  · have := h (fun _ => 1) (fun h0 => by simpa using congrFun h0 0)
    rw [hB'] at this
    simp [quadForm, Fin.sum_univ_succ] at this
    linarith
  · have := h (Pi.single 0 1) (fun h0 => by simpa using congrFun h0 0)
    rw [hB'] at this
    simp [quadForm, Fin.sum_univ_succ] at this
    linarith

/-! ### Lemma 3.17: the order of `s_i s_j` in any rank -/

private lemma pow_eq_wordProd (S : ReflectionSystem n) (i j : Fin n) (k : ℕ) :
    (reflectionMatrix S.B i * reflectionMatrix S.B j) ^ k =
      ((List.replicate k [i, j]).flatten.map (reflectionMatrix S.B)).prod := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ih, List.replicate_succ]; simp [Matrix.mul_assoc]

/-- `(s_i s_j)^k = 1` in rank `n` compared with the rank-2 system on the nodes `i`, `j`. -/
private lemma pow_pair_iff (S : ReflectionSystem n) {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    ((reflectionMatrix S.B i * reflectionMatrix S.B j) ^ k = 1 →
      (reflectionMatrix (S.restrict ![i, j]).B 0 *
        reflectionMatrix (S.restrict ![i, j]).B 1) ^ k = 1) ∧
    ((S.restrict ![i, j]).B.det ≠ 0 →
      (reflectionMatrix (S.restrict ![i, j]).B 0 *
        reflectionMatrix (S.restrict ![i, j]).B 1) ^ k = 1 →
      (reflectionMatrix S.B i * reflectionMatrix S.B j) ^ k = 1) := by
  have hf : Function.Injective ![i, j] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  have hmap : ((List.replicate k [(0 : Fin 2), 1]).flatten.map ![i, j]) =
      (List.replicate k [i, j]).flatten := by
    simp [List.map_flatten]
  rw [pow_eq_wordProd, pow_eq_wordProd (S.restrict ![i, j])]
  constructor
  · intro h
    have := wordProd_sub_eq_of_map S.B ![i, j] hf (List.replicate k [0, 1]).flatten []
      (by rw [hmap, h]; simp)
    exact this
  · intro hdet h
    have := wordProd_map_eq_of_sub S.B ![i, j] hdet (List.replicate k [0, 1]).flatten []
      (by rw [show S.B.submatrix ![i, j] ![i, j] = (S.restrict ![i, j]).B from rfl, h]; simp)
    rw [hmap] at this
    simpa using this

private lemma orderOf_pos_neg_sign (c : ℝ) (k : ℕ) (B B' : ReflectionSystem 2)
    (hB : B.B = !![2, c; c, 2]) (hB' : B'.B = !![-2, c; c, -2]) :
    (reflectionMatrix B'.B 0 * reflectionMatrix B'.B 1) ^ k = 1 ↔
      (reflectionMatrix B.B 0 * reflectionMatrix B.B 1) ^ k = 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  have hPP : P * P = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hr : ∀ i, reflectionMatrix B'.B i = P * reflectionMatrix B.B i * P := by
    intro i
    rw [hB, hB']
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, reflectionMatrix_apply]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [P] <;> ring
  have hpow : (reflectionMatrix B'.B 0 * reflectionMatrix B'.B 1) ^ k =
      P * (reflectionMatrix B.B 0 * reflectionMatrix B.B 1) ^ k * P := by
    induction k with
    | zero => simp [hPP]
    | succ k ih =>
      rw [pow_succ, ih, hr, hr, pow_succ]
      calc _ = P * (reflectionMatrix B.B 0 * reflectionMatrix B.B 1) ^ k * (P * P) *
            reflectionMatrix B.B 0 * (P * P) * reflectionMatrix B.B 1 * P := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hpow]
  constructor
  · intro h
    calc _ = P * P * (reflectionMatrix B.B 0 * reflectionMatrix B.B 1) ^ k * (P * P) := by
            rw [hPP]; simp
      _ = P * (P * (reflectionMatrix B.B 0 * reflectionMatrix B.B 1) ^ k * P) * P := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h]; simp [hPP]
  · intro h; rw [h]; simp [hPP]

/-- **Lemma 3.17** in any rank, for a mixed-sign Coxeter graph `Γ` and nodes `i ≠ j`. If
`δ_i δ_j = 1` then `s_i s_j` has order `m(i, j)` (infinite order, written `0`, for
`m(i, j) = ∞`). If `δ_i δ_j = -1` and `m(i, j) ≠ 2` then it has infinite order. The printed lemma
omits `m(i, j) ≠ 2`; see `lemma_3_17_label_two`. -/
theorem lemma_3_17_orderOf (Γ : MixedSignCoxeterGraph n) {i j : Fin n} (hij : i ≠ j)
    (h : Γ.sign i = Γ.sign j ∨ Γ.weight i j ≠ some 2) :
    orderOf (reflectionMatrix Γ.toBilinearForm i * reflectionMatrix Γ.toBilinearForm j) =
      if Γ.sign i = Γ.sign j then (Γ.weight i j).getD 0 else 0 := by
  have hc0 : Γ.weight i j ≠ some 2 → Γ.toBilinearForm i j ≠ 0 := by
    intro h2
    simp only [MixedSignCoxeterGraph.toBilinearForm, Matrix.of_apply, hij, ↓reduceIte]
    rcases hw : Γ.weight i j with _ | m
    · exact edgeEntry_none_ne_zero
    · refine edgeEntry_ne_zero_of_three_le ?_
      have := Γ.weight_ge_two i j m hw
      have : m ≠ 2 := fun h => h2 (by rw [hw, h])
      omega
  by_cases hs : Γ.sign i = Γ.sign j
  · rw [ite_eq_left hs]
    set S := Γ.toReflectionSystem
    have hm := fun k hk => Γ.weight_ge_two i j k hk
    have hcl := orderOf_rank2_classical (Γ.weight i j) hm
    rw [← hcl, rotationOrder]
    -- the rank-2 form on `{i, j}` is `!![±2, c; c, ±2]`
    have hT : (rank2Graph Sign.pos Sign.pos (Γ.weight i j) hm).toReflectionSystem.B =
        !![2, edgeEntry (Γ.weight i j); edgeEntry (Γ.weight i j), 2] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [MixedSignCoxeterGraph.toReflectionSystem, MixedSignCoxeterGraph.toBilinearForm,
          rank2Graph, Sign.toReal]
    have hR : (S.restrict ![i, j]).B =
        !![2 * (Γ.sign i).toReal, edgeEntry (Γ.weight i j);
          edgeEntry (Γ.weight i j), 2 * (Γ.sign i).toReal] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [S, ReflectionSystem.restrict, MixedSignCoxeterGraph.toReflectionSystem,
          MixedSignCoxeterGraph.toBilinearForm, hij, hij.symm, hs, Γ.weight_symm j i]
    have hrank2 : ∀ k, (reflectionMatrix (S.restrict ![i, j]).B 0 *
        reflectionMatrix (S.restrict ![i, j]).B 1) ^ k = 1 ↔
        (reflectionMatrix (rank2Graph Sign.pos Sign.pos (Γ.weight i j) hm).toReflectionSystem.B 0 *
          reflectionMatrix (rank2Graph Sign.pos Sign.pos (Γ.weight i j) hm).toReflectionSystem.B 1)
          ^ k = 1 := by
      intro k
      cases hsi : Γ.sign i
      · rw [hR, hT, hsi]; simp [Sign.toReal]
      · refine orderOf_pos_neg_sign (edgeEntry (Γ.weight i j)) k _ _ hT ?_
        rw [hR, hsi]; simp [Sign.toReal]
    refine Nat.dvd_antisymm ?_ ?_
    · by_cases hw : Γ.weight i j = none
      · rw [← rotationOrder, hcl, hw]; exact dvd_zero _
      · obtain ⟨m, hw⟩ := Option.ne_none_iff_exists'.mp hw
        -- `det ≠ 0`, so the relation lifts from rank 2
        have hdet : (S.restrict ![i, j]).B.det ≠ 0 := by
          have hsin := sin_pi_div_pos (hm m hw)
          have h1 : (Γ.sign i).toReal * (Γ.sign i).toReal = 1 := by
            cases Γ.sign i <;> simp [Sign.toReal]
          rw [hR, Matrix.det_fin_two_of, hw]
          simp only [edgeEntry]
          have h2 := Real.sin_sq_add_cos_sq (Real.pi / m)
          have : 2 * (Γ.sign i).toReal * (2 * (Γ.sign i).toReal) -
              -2 * Real.cos (Real.pi / m) * (-2 * Real.cos (Real.pi / m)) =
              4 * Real.sin (Real.pi / m) ^ 2 := by
            linear_combination 4 * h1 - 4 * h2
          rw [this]
          positivity
        refine orderOf_dvd_of_pow_eq_one ((pow_pair_iff S hij _).2 hdet ((hrank2 _).mpr ?_))
        exact pow_orderOf_eq_one _
    · exact orderOf_dvd_of_pow_eq_one
        ((hrank2 _).mp ((pow_pair_iff S hij _).1 (pow_orderOf_eq_one _)))
  · rw [ite_eq_right hs, orderOf_eq_zero_iff']
    have hc := hc0 (h.resolve_left hs)
    intro k hk
    cases hi : Γ.sign i <;> cases hj : Γ.sign j
    · exact absurd (hi.trans hj.symm) hs
    · exact adjacent_pm_infinite_order Γ i j hij hi hj hc k hk
    · intro hpow
      have hc' : Γ.toBilinearForm j i ≠ 0 := by rwa [Γ.toBilinearForm_symm.apply i j]
      refine adjacent_pm_infinite_order Γ j i hij.symm hj hi hc' k hk ?_
      have hsq := reflectionMatrix_mul_self Γ.toReflectionSystem j
      change reflectionMatrix Γ.toBilinearForm j * reflectionMatrix Γ.toBilinearForm j = 1 at hsq
      have hsc : SemiconjBy (reflectionMatrix Γ.toBilinearForm j)
          (reflectionMatrix Γ.toBilinearForm i * reflectionMatrix Γ.toBilinearForm j)
          (reflectionMatrix Γ.toBilinearForm j * reflectionMatrix Γ.toBilinearForm i) := by
        simp [SemiconjBy, Matrix.mul_assoc]
      have := (hsc.pow_right k).eq
      rw [hpow, mul_one] at this
      calc _ = (reflectionMatrix Γ.toBilinearForm j * reflectionMatrix Γ.toBilinearForm i) ^ k *
            (reflectionMatrix Γ.toBilinearForm j * reflectionMatrix Γ.toBilinearForm j) := by
              rw [hsq, mul_one]
        _ = 1 := by rw [← mul_assoc, ← this, hsq]
    · exact absurd (hi.trans hj.symm) hs

/-- **Lemma 3.17, erratum**: when `m(i, j) = 2`, the element `s_i s_j` has order `2` whatever the
signs are, so the printed claim "if `δ_i δ_j = -1` then `s_i s_j` has infinite order" needs
`m(i, j) ≠ 2`. -/
theorem lemma_3_17_label_two (Γ : MixedSignCoxeterGraph n) {i j : Fin n} (hij : i ≠ j)
    (h2 : Γ.weight i j = some 2) :
    orderOf (reflectionMatrix Γ.toBilinearForm i * reflectionMatrix Γ.toBilinearForm j) = 2 := by
  have h0 : Γ.toBilinearForm i j = 0 := by
    simp [MixedSignCoxeterGraph.toBilinearForm, hij, h2, edgeEntry]
  have hcomm := reflectionMatrix_comm_of_orthogonal Γ.toReflectionSystem h0
  have hi := reflectionMatrix_mul_self Γ.toReflectionSystem i
  have hj := reflectionMatrix_mul_self Γ.toReflectionSystem j
  change reflectionMatrix Γ.toBilinearForm i * reflectionMatrix Γ.toBilinearForm j =
    reflectionMatrix Γ.toBilinearForm j * reflectionMatrix Γ.toBilinearForm i at hcomm
  change reflectionMatrix Γ.toBilinearForm i * reflectionMatrix Γ.toBilinearForm i = 1 at hi
  change reflectionMatrix Γ.toBilinearForm j * reflectionMatrix Γ.toBilinearForm j = 1 at hj
  refine orderOf_eq_prime ?_ ?_
  · rw [pow_two]
    calc _ = reflectionMatrix Γ.toBilinearForm i * (reflectionMatrix Γ.toBilinearForm j *
          reflectionMatrix Γ.toBilinearForm i) * reflectionMatrix Γ.toBilinearForm j := by
            simp only [Matrix.mul_assoc]
      _ = (reflectionMatrix Γ.toBilinearForm i * reflectionMatrix Γ.toBilinearForm i) *
          (reflectionMatrix Γ.toBilinearForm j * reflectionMatrix Γ.toBilinearForm j) := by
            rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hi, hj, one_mul]
  · intro h
    have h1 := congrFun (congrFun h i) i
    simp only [Matrix.mul_apply, reflectionMatrix_apply, Matrix.one_apply] at h1
    have hd := Γ.toBilinearForm_diag_ne_zero i
    rw [Finset.sum_eq_single i] at h1
    · simp [hd, hij] at h1
    · intro b _ hb
      by_cases hbj : b = j
      · subst hbj; simp [h0, hij]
      · simp [hb, hbj]
    · simp

/-! ### Lemma 3.14 and Remark 3.15 -/

/-- **Lemma 3.14**: for `m ∈ {3, 4, …, ∞}` the group `W(A₂(+,-)[m])` has the presentation
`⟨s₁, s₂ | s₁² = s₂² = 1⟩`. It is the infinite dihedral group, with `s₁`, `s₂` its two standard
reflections. -/
theorem lemma_3_14_infinite_dihedral (m : Option ℕ) (hm : ∀ k, m = some k → 2 ≤ k)
    (h2 : m ≠ some 2) :
    ∃ e : DihedralGroup 0 ≃* (rank2Graph Sign.pos Sign.neg m hm).toReflectionSystem.W_group,
      e (.sr 0) = (rank2Graph Sign.pos Sign.neg m hm).toReflectionSystem.generator 0 ∧
        e (.sr 1) = (rank2Graph Sign.pos Sign.neg m hm).toReflectionSystem.generator 1 := by
  have h0 := (rank2Graph Sign.pos Sign.neg m hm).toReflectionSystem.rank2MulEquivDihedral_sr_zero
  have h1 := (rank2Graph Sign.pos Sign.neg m hm).toReflectionSystem.rank2MulEquivDihedral_sr_one
  generalize
    (rank2Graph Sign.pos Sign.neg m hm).toReflectionSystem.rank2MulEquivDihedral = e at h0 h1
  revert e
  rw [orderOf_rank2_mixed m hm h2]
  exact fun e h0 h1 => ⟨e, h0, h1⟩

/-- **Remark 3.15**: `sig B = (1, 1, 0)` for `A₂(+,-)[m]`, for every label `m`. -/
theorem remark_3_15_signature (m : Option ℕ) (hm : ∀ k, m = some k → 2 ≤ k) :
    (rank2Graph Sign.pos Sign.neg m hm).toReflectionSystem.signature = (1, 1, 0) := by
  set S := (rank2Graph Sign.pos Sign.neg m hm).toReflectionSystem with hS
  have hB : S.B = !![2, edgeEntry m; edgeEntry m, -2] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hS, MixedSignCoxeterGraph.toReflectionSystem, MixedSignCoxeterGraph.toBilinearForm,
        rank2Graph, Sign.toReal]
  have hdet : S.B.det < 0 := by rw [hB]; exact det_rank2_pm_neg _
  have hprod := S.B_isHermitian.det_eq_prod_eigenvalues
  rw [Fin.prod_univ_two] at hprod
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hprod
  rw [hprod] at hdet
  simp only [signature, posEigenCount, negEigenCount, zeroEigenCount, Finset.card_filter,
    Fin.sum_univ_two]
  rcases mul_neg_iff.mp hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [h1, h2, h1.not_gt, h2.not_gt, h1.ne, h2.ne, h1.ne', h2.ne']

/-! ### Remark 3.23 and Lemma 3.25 for the groups of the graphs -/

private lemma W_group_equiv_int {S : ReflectionSystem n} {gen : Fin n → Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i, reflectionMatrix S.B i = (gen i).map (Int.cast : ℤ → ℝ)) :
    Nonempty (Submonoid.closure (Set.range gen) ≃* S.W_group) := by
  let F : Matrix (Fin n) (Fin n) ℤ →* Matrix (Fin n) (Fin n) ℝ :=
    (Int.castRingHom ℝ).mapMatrix.toMonoidHom
  have hF : Function.Injective F := Matrix.map_injective Int.cast_injective
  have hm : (Submonoid.closure (Set.range gen)).map F = S.W_group := by
    rw [MonoidHom.map_mclosure, W_group, generatingReflections, ← Set.range_comp]
    congr 2
    funext i
    exact (h i).symm
  exact ⟨((Submonoid.closure (Set.range gen)).equivMapOfInjective F hF).trans
    (MulEquiv.submonoidCongr hm)⟩

private lemma cycle_gens_neg (i : Fin 3) :
    reflectionMatrix (cycleGraph Sign.neg 3).toReflectionSystem.B i =
      ((![s0Z', s1Z', s2Z'] : Fin 3 → _) i).map (Int.cast : ℤ → ℝ) := by
  change reflectionMatrix (cycleGraph Sign.neg 3).toBilinearForm i = _
  rw [(definition_3_24_cycle_forms 3 le_rfl).2]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [reflectionMatrix_apply, cycleNegForm, s0Z', s1Z', s2Z'] <;> norm_num

private lemma cycle_gens_pos (i : Fin 3) :
    reflectionMatrix (cycleGraph Sign.pos 3).toReflectionSystem.B i =
      (sA2TildeZ i).map (Int.cast : ℤ → ℝ) := by
  change reflectionMatrix (cycleGraph Sign.pos 3).toBilinearForm i = _
  rw [(definition_3_24_cycle_forms 3 le_rfl).1]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [reflectionMatrix_apply, cyclePosForm, sA2TildeZ] <;> norm_num

private lemma W_neg_equiv : Nonempty (W_tildeAminus2Z ≃*
    (cycleGraph Sign.neg 3).toReflectionSystem.W_group) := by
  have h := W_group_equiv_int cycle_gens_neg
  have hr : Set.range (![s0Z', s1Z', s2Z'] : Fin 3 → _) = {s0Z', s1Z', s2Z'} := by
    ext M
    simp only [Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [eq_comm]
  rwa [hr] at h

/-- **Remark 3.23** for the graph: `W(Ã₋₂) ≅ S₄`. -/
theorem remark_3_23_graph :
    Nonempty ((cycleGraph Sign.neg 3).toReflectionSystem.W_group ≃* Equiv.Perm (Fin 4)) := by
  obtain ⟨e⟩ := W_neg_equiv
  exact ⟨e.symm.trans remark_3_23_tildeAminus2_iso_S4.symm⟩

/-- **Lemma 3.25** for the graphs: for the 3-cycle `Γ = Ã₂`, `W(Γ)` and `W(Γ₋)` are not
isomorphic. -/
theorem lemma_3_25_graph :
    IsEmpty ((cycleGraph Sign.pos 3).toReflectionSystem.W_group ≃*
      (cycleGraph Sign.neg 3).toReflectionSystem.W_group) := by
  obtain ⟨e⟩ := W_neg_equiv
  obtain ⟨f⟩ := W_group_equiv_int cycle_gens_pos
  exact ⟨fun g => lemma_3_25_not_isomorphic.false ((f.trans g).trans e.symm)⟩

/-! ### Example 3.33, Theorems 1.7 and 3.34 -/

/-- Example 3.33 as a bipartite reflection system, with parts `{0, 3, 5}` and `{1, 2, 4}`. -/
noncomputable def example333Bipartite : BipartiteReflectionSystem 6 where
  toReflectionSystem := example333Graph.toReflectionSystem
  part i := decide (i = 0 ∨ i = 3 ∨ i = 5)
  bipartite_edges i j h hij := by
    change example333Graph.toBilinearForm i j = 0
    rw [example333Graph, simplyLacedGraph_bilinearForm_apply, ite_eq_right hij, ite_eq_right]
    revert i j
    decide

/-- **Theorems 1.7 and 3.34** as printed: a bipartite mixed-sign Coxeter graph `Γ` (Example 3.33,
with a bipartition `G`) and a bipartite principal element (one part, then the other) whose
spectral radius is larger than that of another principal element, so it is not `Λ(Γ)`. -/
theorem theorem_3_34_bipartite_not_minimal :
    ∃ (Γ : MixedSignCoxeterGraph 6) (G : BipartiteReflectionSystem 6) (a b w : List (Fin 6)),
      G.toReflectionSystem = Γ.toReflectionSystem ∧
      (∀ i ∈ a, G.part i = true) ∧ (∀ i ∈ b, G.part i = false) ∧
      IsPrincipalWord (a ++ b) ∧ IsPrincipalWord w ∧
      spectralRadius (Γ.toReflectionSystem.wordProd w) <
        spectralRadius (Γ.toReflectionSystem.wordProd (a ++ b)) ∧
      minPrincipalSpectralRadius Γ.toReflectionSystem <
        spectralRadius (Γ.toReflectionSystem.wordProd (a ++ b)) := by
  have hlt := theorem_3_34_spectralRadius.2.2
  have hp : IsPrincipalWord [(0 : Fin 6), 1, 2, 3, 4, 5] :=
    ⟨by decide, fun i => by revert i; decide⟩
  refine ⟨example333Graph, example333Bipartite, [0, 3, 5], [1, 2, 4], [0, 1, 2, 3, 4, 5], rfl,
    by simp [example333Bipartite], by simp [example333Bipartite],
    ⟨by decide, fun i => by revert i; decide⟩, hp, hlt, lt_of_le_of_lt ?_ hlt⟩
  obtain ⟨σ, hσ⟩ := (definition_2_53_isPrincipalWord_iff _).mp hp
  rw [wLinEx333, hσ]
  exact minPrincipalSpectralRadius_le _ σ

/-! ### Example 3.13: the six roots of `A₂` -/

/-- **Example 3.13** (`m = 3`): the classical system `A₂(+,+)[3]` has exactly six roots,
`±e₁`, `±e₂` and `±(e₁ + e₂)`. -/
theorem example_3_13_six_roots (hm : ∀ k, some 3 = some k → 2 ≤ k) :
    (rank2Graph Sign.pos Sign.pos (some 3) hm).toReflectionSystem.roots =
      {![1, 0], ![0, 1], ![1, 1], -![1, 0], -![0, 1], -![1, 1]} := by
  set S := (rank2Graph Sign.pos Sign.pos (some 3) hm).toReflectionSystem with hS
  have hB : S.B = !![2, -1; -1, 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hS, MixedSignCoxeterGraph.toReflectionSystem, MixedSignCoxeterGraph.toBilinearForm,
        rank2Graph, Sign.toReal, edgeEntry_three]
  have h0 : ∀ x y : ℝ, reflectionMatrix S.B 0 *ᵥ ![x, y] = ![-x + y, y] := fun x y => by
    rw [hB]; ext a
    fin_cases a <;> simp [mulVec, dotProduct, Fin.sum_univ_two, reflectionMatrix_apply]; ring
  have h1 : ∀ x y : ℝ, reflectionMatrix S.B 1 *ᵥ ![x, y] = ![x, x - y] := fun x y => by
    rw [hB]; ext a
    fin_cases a <;> simp [mulVec, dotProduct, Fin.sum_univ_two, reflectionMatrix_apply]; ring
  have he0 : (Pi.single 0 1 : Fin 2 → ℝ) = ![1, 0] := by ext a; fin_cases a <;> simp
  have he1 : (Pi.single 1 1 : Fin 2 → ℝ) = ![0, 1] := by ext a; fin_cases a <;> simp
  ext v
  constructor
  · rintro ⟨w, i, rfl⟩
    induction w with
    | nil =>
      rw [wp_nil, one_mulVec]
      fin_cases i
      · left; exact he0
      · right; left; exact he1
    | cons a t ih =>
      rw [wp_cons, ← mulVec_mulVec]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_cons, neg_empty] at ih ⊢
      rcases ih with h | h | h | h | h | h <;> rw [h] <;> fin_cases a <;>
        simp only [Fin.zero_eta, Fin.mk_one, h0, h1] <;> norm_num
  · have r0 : ![1, 0] ∈ S.roots := he0 ▸ S.simple_mem_roots 0
    have r1 : ![0, 1] ∈ S.roots := he1 ▸ S.simple_mem_roots 1
    have r2 : ![1, 1] ∈ S.roots := by
      have := S.roots_mulVec_mem r1 [0]
      rw [wp_singleton, h0] at this
      simpa using this
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [r0, r1, r2, S.roots_neg_mem r0, S.roots_neg_mem r1, S.roots_neg_mem r2]

/-! ### Proposition 3.12 and Example 3.16: words and roots of `A₂(+,-)` -/

section A2pm

/-- The reflection system `A₂(+,-)[3]` of Example 3.16. -/
noncomputable def A2pmSystem : ReflectionSystem 2 :=
  (rank2Graph Sign.pos Sign.neg (some 3) (by rintro k ⟨⟩; norm_num)).toReflectionSystem

private lemma A2pm_gen : reflectionMatrix A2pmSystem.B 0 = s0A2PM ∧
    reflectionMatrix A2pmSystem.B 1 = s1A2PM := by
  have h := rank2_pm_generators (some 3) (by rintro k ⟨⟩; norm_num)
  rw [edgeEntry_three] at h
  exact h

private lemma A2pm_s0 (x y : ℝ) : reflectionMatrix A2pmSystem.B 0 *ᵥ ![x, y] = ![-x + y, y] := by
  rw [A2pm_gen.1]
  ext a
  fin_cases a <;> simp [s0A2PM, s0PM, mulVec, dotProduct, Fin.sum_univ_two]

private lemma A2pm_s1 (x y : ℝ) :
    reflectionMatrix A2pmSystem.B 1 *ᵥ ![x, y] = ![x, -x - y] := by
  rw [A2pm_gen.2]
  ext a
  fin_cases a <;> simp [s1A2PM, s1PM, mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma e0_eq : (Pi.single 0 1 : Fin 2 → ℝ) = ![1, 0] := by ext a; fin_cases a <;> simp
private lemma e1_eq : (Pi.single 1 1 : Fin 2 → ℝ) = ![0, 1] := by ext a; fin_cases a <;> simp

private lemma fib_real (k : ℕ) : (Nat.fib (k + 2) : ℝ) = Nat.fib k + Nat.fib (k + 1) := by
  rw [Nat.fib_add_two]; push_cast; rfl

/-- The images of `e₁` under the alternating words `1, s₂, s₁s₂, s₂s₁s₂, …` of Example 3.16. -/
theorem example_3_16_orbit (k : ℕ) :
    A2pmSystem.wordProd (altList 0 1 (2 * k)) *ᵥ Pi.single 0 1 =
        (-1 : ℝ) ^ k • ![(Nat.fib (2 * k + 1) : ℝ), (Nat.fib (2 * k) : ℝ)] ∧
      A2pmSystem.wordProd (altList 0 1 (2 * k + 1)) *ᵥ Pi.single 0 1 =
        (-1 : ℝ) ^ k • ![(Nat.fib (2 * k + 1) : ℝ), -(Nat.fib (2 * k + 2) : ℝ)] := by
  have step : ∀ k, A2pmSystem.wordProd (altList 0 1 (2 * k)) *ᵥ Pi.single 0 1 =
        (-1 : ℝ) ^ k • ![(Nat.fib (2 * k + 1) : ℝ), (Nat.fib (2 * k) : ℝ)] →
      A2pmSystem.wordProd (altList 0 1 (2 * k + 1)) *ᵥ Pi.single 0 1 =
        (-1 : ℝ) ^ k • ![(Nat.fib (2 * k + 1) : ℝ), -(Nat.fib (2 * k + 2) : ℝ)] := by
    intro k h
    rw [altList_succ, wp_cons, ← mulVec_mulVec, h, mulVec_smul]
    simp only [Nat.mul_mod_right, ↓reduceIte, A2pm_s1]
    rw [fib_real (2 * k)]
    congr 2
    ring_nf
  have h : A2pmSystem.wordProd (altList 0 1 (2 * k)) *ᵥ Pi.single 0 1 =
      (-1 : ℝ) ^ k • ![(Nat.fib (2 * k + 1) : ℝ), (Nat.fib (2 * k) : ℝ)] := by
    induction k with
    | zero => simp [altList, wp_nil, e0_eq]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, altList_succ, wp_cons, ← mulVec_mulVec,
        step k ih, mulVec_smul]
      simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte, A2pm_s0]
      rw [pow_succ, fib_real (2 * k + 1), mul_smul]
      congr 1
      ext a
      fin_cases a <;> simp; ring
  exact ⟨h, step k h⟩

/-- A word of `q` letters moves `e₁` to a vector with `|x| + |y| ≤ F_{q+2}`. -/
private lemma orbit_bound (v : List (Fin 2)) :
    ∃ x y : ℝ, A2pmSystem.wordProd v *ᵥ Pi.single 0 1 = ![x, y] ∧
      |x| ≤ Nat.fib (v.length + 1) ∧ |y| ≤ Nat.fib (v.length + 1) ∧
      |x| + |y| ≤ Nat.fib (v.length + 2) := by
  induction v with
  | nil => exact ⟨1, 0, by simp [wp_nil, e0_eq], by simp, by simp, by simp⟩
  | cons a t ih =>
    obtain ⟨x, y, h, hx, hy, hxy⟩ := ih
    rw [wp_cons, ← mulVec_mulVec, h, List.length_cons]
    have hfib := fib_real (t.length + 1)
    have hmono : (Nat.fib (t.length + 1) : ℝ) ≤ Nat.fib (t.length + 1 + 1) := by
      exact_mod_cast Nat.fib_le_fib_succ
    fin_cases a
    · refine ⟨-x + y, y, A2pm_s0 x y, ?_, hy.trans hmono, ?_⟩ <;>
        have := abs_add_le (-x) y <;> rw [abs_neg] at this
      · exact this.trans hxy
      · rw [hfib]; linarith
    · refine ⟨x, -x - y, A2pm_s1 x y, hx.trans hmono, ?_, ?_⟩ <;>
        have := abs_sub (-x) y <;> rw [abs_neg] at this
      · exact this.trans hxy
      · rw [hfib]; linarith

/-- The alternating words of `A₂(+,-)` are reduced: `l(w_p) = p`. -/
theorem len_altList_A2pm (p : ℕ) :
    len A2pmSystem (A2pmSystem.wordProd (altList 0 1 p)) = p := by
  obtain ⟨v, hv, hvp⟩ := exists_word_len A2pmSystem (altList 0 1 p)
  have hle := len_le A2pmSystem (altList 0 1 p)
  rw [length_altList] at hle
  refine le_antisymm hle ?_
  obtain ⟨x, y, h, -, -, hxy⟩ := orbit_bound v
  have hsum : |x| + |y| = Nat.fib (p + 2) := by
    rw [hvp] at h
    rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
    · rw [(example_3_16_orbit k).1] at h
      have hx := congrFun h 0
      have hy := congrFun h 1
      simp only [Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul] at hx hy
      rw [← hx, ← hy, abs_mul, abs_mul, fib_real]
      simp [add_comm]
    · rw [(example_3_16_orbit k).2] at h
      have hx := congrFun h 0
      have hy := congrFun h 1
      simp only [Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul] at hx hy
      rw [← hx, ← hy, abs_mul, abs_mul, fib_real (2 * k + 1)]
      simp
  rw [hsum] at hxy
  have hfib : Nat.fib (p + 2) ≤ Nat.fib (v.length + 2) := by exact_mod_cast hxy
  have := Nat.fib_add_two_strictMono.le_iff_le.mp hfib
  omega

/-- **Proposition 3.12** as printed: in `A₂(+,-)[3]` there are words `w_p` with
`w_{p+1} = s_i w_p`, `l(w_{p+1}) > l(w_p)`, and `w_p e₁ ∉ Φ⁺` for infinitely many `p`.
(The `w_p` are general elements of `W`. The printed text calls them principal elements, but a
principal element of a rank-2 system has two letters.) -/
theorem proposition_3_12_words :
    ∃ w : ℕ → List (Fin 2),
      (∀ p, ∃ i, w (p + 1) = i :: w p) ∧
      (∀ p, len A2pmSystem (A2pmSystem.wordProd (w p)) <
        len A2pmSystem (A2pmSystem.wordProd (w (p + 1)))) ∧
      {p | ¬ IsPositive (A2pmSystem.wordProd (w p) *ᵥ e 0)}.Infinite := by
  refine ⟨altList 0 1, fun p => ⟨_, altList_succ 0 1 p⟩, fun p => ?_, ?_⟩
  · rw [len_altList_A2pm, len_altList_A2pm]; omega
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
      (fun a b h => by simpa using h) fun k => ?_
    rintro ⟨-, hpos⟩
    rw [e, (example_3_16_orbit k).2] at hpos
    have h0 := hpos 0
    have h1 := hpos 1
    simp only [Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul] at h0 h1
    have f0 : (0 : ℝ) < Nat.fib (2 * k + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have f1 : (0 : ℝ) < Nat.fib (2 * k + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    rcases neg_one_pow_eq_or ℝ k with hk | hk <;> rw [hk] at h0 h1 <;> linarith

/-- **Example 3.16**, second formula, with the sign that the printed text omits:
`s₂ (s₁ s₂)^k = (-1)^k [f_{2k+1}, f_{2k}; -f_{2k+2}, -f_{2k+1}]`. -/
theorem example_3_16_s2_mul_pow (k : ℕ) :
    s1A2PM * (s0A2PM * s1A2PM) ^ k = (-1 : ℝ) ^ k •
      !![(Nat.fib (2 * k + 1) : ℝ), (Nat.fib (2 * k) : ℝ);
        -(Nat.fib (2 * k + 2) : ℝ), -(Nat.fib (2 * k + 1) : ℝ)] := by
  rcases k with _ | k
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [s1A2PM, s1PM]
  · rw [a2_pm_3_fibonacci_powers (k + 1) (by omega), Matrix.mul_smul]
    congr 1
    have h1 := fib_real (2 * (k + 1))
    have h2 := fib_real (2 * k + 1)
    rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at h2
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [s1A2PM, s1PM, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- **Example 3.16**, the roots of `A₂(+,-)[3]`: up to sign they are `(f_{2k+1}, f_{2k})`,
`(f_{2k+1}, -f_{2k+2})`, `(f_{2k+2}, f_{2k+1})` and `(f_{2k}, -f_{2k+1})` for `k ≥ 0`. -/
theorem example_3_16_roots (v : Fin 2 → ℝ) :
    v ∈ A2pmSystem.roots ↔ ∃ (k : ℕ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      (v = σ • ![(Nat.fib (2 * k + 1) : ℝ), (Nat.fib (2 * k) : ℝ)] ∨
        v = σ • ![(Nat.fib (2 * k + 1) : ℝ), -(Nat.fib (2 * k + 2) : ℝ)] ∨
        v = σ • ![(Nat.fib (2 * k + 2) : ℝ), (Nat.fib (2 * k + 1) : ℝ)] ∨
        v = σ • ![(Nat.fib (2 * k) : ℝ), -(Nat.fib (2 * k + 1) : ℝ)]) := by
  have neg_ok : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (-σ = 1 ∨ -σ = -1) := by
    rintro σ (rfl | rfl) <;> norm_num
  constructor
  · rintro ⟨w, i, rfl⟩
    induction w with
    | nil =>
      rw [wp_nil, one_mulVec]
      fin_cases i
      · exact ⟨0, 1, Or.inl rfl, Or.inl (by simp [e0_eq])⟩
      · exact ⟨0, -1, Or.inr rfl, Or.inr (Or.inr (Or.inr (by simp [e1_eq])))⟩
    | cons a t ih =>
      rw [wp_cons, ← mulVec_mulVec]
      obtain ⟨k, σ, hσ, ih⟩ := ih
      have f1 := fib_real (2 * k)
      have f2 := fib_real (2 * k + 1)
      have ha : a = 0 ∨ a = 1 := by revert a; decide
      rcases ih with h | h | h | h <;> rw [h, mulVec_smul] <;> rcases ha with rfl | rfl
      · rw [A2pm_s0]
        rcases k with _ | j
        · exact ⟨0, -σ, neg_ok σ hσ, Or.inl (by ext a; fin_cases a <;> simp)⟩
        · refine ⟨j, -σ, neg_ok σ hσ, Or.inr (Or.inl ?_)⟩
          have f0 := fib_real (2 * j + 1)
          ext a
          fin_cases a <;> simp [mul_add] at f0 ⊢; rw [f0]; ring
      · rw [A2pm_s1]
        refine ⟨k, σ, hσ, Or.inr (Or.inl ?_)⟩
        rw [f1, neg_add_rev, sub_eq_add_neg]
      · rw [A2pm_s0]
        refine ⟨k + 1, -σ, neg_ok σ hσ, Or.inl ?_⟩
        ext a
        fin_cases a <;> simp [mul_add, f2]
      · rw [A2pm_s1]
        refine ⟨k, σ, hσ, Or.inl ?_⟩
        ext a
        fin_cases a <;> simp [f1]
      · rw [A2pm_s0]
        refine ⟨k, -σ, neg_ok σ hσ, Or.inr (Or.inr (Or.inr ?_))⟩
        ext a
        fin_cases a <;> simp [f1]
      · rw [A2pm_s1]
        refine ⟨k + 1, σ, hσ, Or.inr (Or.inr (Or.inr ?_))⟩
        ext a
        fin_cases a <;> simp [mul_add, f2]; ring
      · rw [A2pm_s0]
        refine ⟨k, -σ, neg_ok σ hσ, Or.inr (Or.inr (Or.inl ?_))⟩
        ext a
        fin_cases a <;> simp [f1]; ring
      · rw [A2pm_s1]
        rcases k with _ | j
        · exact ⟨0, -σ, neg_ok σ hσ, Or.inr (Or.inr (Or.inr (by
            ext a; fin_cases a <;> simp)))⟩
        · refine ⟨j, σ, hσ, Or.inr (Or.inr (Or.inl ?_))⟩
          have f0 := fib_real (2 * j + 1)
          ext a
          fin_cases a <;> simp [mul_add] at f0 ⊢; rw [f0]; ring
  · rintro ⟨k, σ, hσ, h⟩
    have sg : ∀ {u : Fin 2 → ℝ}, u ∈ A2pmSystem.roots → σ • u ∈ A2pmSystem.roots := by
      intro u hu
      rcases hσ with rfl | rfl
      · simpa using hu
      · simpa using A2pmSystem.roots_neg_mem hu
    have m0 : ∀ {x y : ℝ}, ![x, y] ∈ A2pmSystem.roots → ![-x + y, y] ∈ A2pmSystem.roots := by
      intro x y hu
      have := A2pmSystem.roots_mulVec_mem hu [0]
      rwa [wp_singleton, A2pm_s0] at this
    have m1 : ∀ {x y : ℝ}, ![x, y] ∈ A2pmSystem.roots → ![x, -x - y] ∈ A2pmSystem.roots := by
      intro x y hu
      have := A2pmSystem.roots_mulVec_mem hu [1]
      rwa [wp_singleton, A2pm_s1] at this
    have key : ∀ k : ℕ,
        ![(Nat.fib (2 * k + 1) : ℝ), (Nat.fib (2 * k) : ℝ)] ∈ A2pmSystem.roots ∧
        ![(Nat.fib (2 * k + 1) : ℝ), -(Nat.fib (2 * k + 2) : ℝ)] ∈ A2pmSystem.roots ∧
        ![(Nat.fib (2 * k + 2) : ℝ), (Nat.fib (2 * k + 1) : ℝ)] ∈ A2pmSystem.roots ∧
        ![(Nat.fib (2 * k) : ℝ), -(Nat.fib (2 * k + 1) : ℝ)] ∈ A2pmSystem.roots := by
      -- the second and third families follow from the first and fourth
      have aux : ∀ k : ℕ,
          ![(Nat.fib (2 * k + 1) : ℝ), (Nat.fib (2 * k) : ℝ)] ∈ A2pmSystem.roots →
          ![(Nat.fib (2 * k) : ℝ), -(Nat.fib (2 * k + 1) : ℝ)] ∈ A2pmSystem.roots →
          ![(Nat.fib (2 * k + 1) : ℝ), -(Nat.fib (2 * k + 2) : ℝ)] ∈ A2pmSystem.roots ∧
          ![(Nat.fib (2 * k + 2) : ℝ), (Nat.fib (2 * k + 1) : ℝ)] ∈ A2pmSystem.roots := by
        intro k h1 h4
        have f1 := fib_real (2 * k)
        constructor
        · convert m1 h1 using 3
          rw [f1]; ring
        · convert A2pmSystem.roots_neg_mem (m0 h4) using 1
          ext a
          fin_cases a <;> simp [f1]; ring
      intro k
      induction k with
      | zero =>
        have h1 : ![(Nat.fib (2 * 0 + 1) : ℝ), (Nat.fib (2 * 0) : ℝ)] ∈ A2pmSystem.roots := by
          have := A2pmSystem.simple_mem_roots 0
          rw [e0_eq] at this
          simpa using this
        have h4 : ![(Nat.fib (2 * 0) : ℝ), -(Nat.fib (2 * 0 + 1) : ℝ)] ∈ A2pmSystem.roots := by
          have := A2pmSystem.roots_neg_mem (A2pmSystem.simple_mem_roots 1)
          rw [e1_eq] at this
          simpa using this
        exact ⟨h1, (aux 0 h1 h4).1, (aux 0 h1 h4).2, h4⟩
      | succ k ih =>
        have f2 := fib_real (2 * k + 1)
        have h1 : ![(Nat.fib (2 * (k + 1) + 1) : ℝ), (Nat.fib (2 * (k + 1)) : ℝ)] ∈
            A2pmSystem.roots := by
          convert A2pmSystem.roots_neg_mem (m0 ih.2.1) using 1
          ext a
          fin_cases a <;> simp [mul_add, f2]; ring
        have h4 : ![(Nat.fib (2 * (k + 1)) : ℝ), -(Nat.fib (2 * (k + 1) + 1) : ℝ)] ∈
            A2pmSystem.roots := by
          convert m1 ih.2.2.1 using 1
          ext a
          fin_cases a <;> simp [mul_add, f2]; ring
        exact ⟨h1, (aux _ h1 h4).1, (aux _ h1 h4).2, h4⟩
    obtain ⟨h1, h2, h3, h4⟩ := key k
    rcases h with rfl | rfl | rfl | rfl
    exacts [sg h1, sg h2, sg h3, sg h4]

end A2pm

/-! ### Example 3.29 and Remark 3.30: `Λ(Γ)` -/

section MinimumRadius

private lemma simplyLaced_path_isAcyclic (sign : Fin n → Sign) :
    (simplyLacedGraph sign pathAdj pathAdj_symm).toReflectionSystem.diagram.IsAcyclic := by
  refine SimpleGraph.IsAcyclic.anti ?_ (SimpleGraph.isAcyclic_pathGraph n)
  intro i j h
  obtain ⟨hij, hB⟩ := h
  change (simplyLacedGraph sign pathAdj pathAdj_symm).toBilinearForm i j ≠ 0 at hB
  rw [simplyLacedGraph_bilinearForm_apply, ite_eq_right hij] at hB
  have hadj : pathAdj i j = true := by
    by_contra hne
    simp [hne] at hB
  rw [SimpleGraph.pathGraph_adj]
  simpa [pathAdj] using hadj

/-- `A₃(+,+,-)` of Example 3.29. -/
def A3ppmGraph : MixedSignCoxeterGraph 3 :=
  simplyLacedGraph (fun i => if i = 2 then Sign.neg else Sign.pos) pathAdj pathAdj_symm

private def sA3ppmZ (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  match i with
  | 0 => !![-1, 1, 0; 0, 1, 0; 0, 0, 1]
  | 1 => !![1, 0, 0; 1, -1, 1; 0, 0, 1]
  | 2 => !![1, 0, 0; 0, 1, 0; 0, -1, -1]

private lemma A3ppm_gen (i : Fin 3) :
    reflectionMatrix A3ppmGraph.toBilinearForm i = (sA3ppmZ i).map (Int.cast : ℤ → ℝ) := by
  ext r c
  simp only [reflectionMatrix_apply, A3ppmGraph, simplyLacedGraph_bilinearForm_apply,
    Matrix.map_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [pathAdj, sA3ppmZ, Sign.toReal] <;> norm_num

private lemma A3ppm_word : A3ppmGraph.toReflectionSystem.wordProd [0, 1, 2] =
    (!![0, -2, -1; 1, -2, -1; 0, -1, -1] : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) := by
  rw [wordProd_eq_map_intCast _ _ A3ppm_gen]
  congr 1
  decide

private lemma A3ppm_radius :
    spectralRadius (A3ppmGraph.toReflectionSystem.wordProd [0, 1, 2]) = 1 := by
  have hev : HasEigenC (A3ppmGraph.toReflectionSystem.wordProd [0, 1, 2]) ((-1 : ℝ) : ℂ) := by
    refine hasEigenC_of_real (v := ![1, 0, 1]) (fun h0 => by simpa using congrFun h0 0) ?_
    rw [A3ppm_word]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]
  refine le_antisymm (spectralRadius_le_of_forall _ zero_le_one fun μ hμ => ?_) ?_
  · obtain ⟨v, hv, heig⟩ := hμ
    rw [A3ppm_word, map_intCast_map_ofReal] at heig
    set M : Matrix (Fin 3) (Fin 3) ℤ := !![0, -2, -1; 1, -2, -1; 0, -1, -1] with hM
    obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
    have hann : (M.map (Int.cast : ℤ → ℂ) + 1) ^ 3 = 0 := by
      have h0 : (M + 1) ^ 3 = 0 := by rw [hM]; decide
      have h := congrArg (Int.castRingHom ℂ).mapMatrix h0
      simpa only [map_add, map_pow, map_one, map_zero, RingHom.mapMatrix_apply,
        Int.coe_castRingHom] using h
    have heig' : (M.map (Int.cast : ℤ → ℂ) + 1) *ᵥ v = (μ + 1) • v := by
      rw [add_mulVec, one_mulVec, heig, add_smul, one_smul]
    have key := congrArg (fun A => (A *ᵥ v) i) hann
    simp only [pow_mulVec_of_mulVec_eq_smul heig', zero_mulVec, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at key
    have h3 : μ + 1 = 0 := by
      simpa using (mul_eq_zero.mp key).resolve_right hi
    rw [eq_neg_of_add_eq_zero_left h3]
    simp
  · simpa using norm_le_spectralRadius _ hev

private lemma A2pm_radius : spectralRadius wA2 = (3 + √5) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hs3 : √5 ≤ 3 := by nlinarith
  have hev : HasEigenC wA2 ((-((3 + √5) / 2) : ℝ) : ℂ) := by
    refine hasEigenC_of_real (v := ![-1, -((3 + √5) / 2) + 2])
      (fun h0 => by simpa using congrFun h0 0) ?_
    rw [wA2_eq, wA2Z_eq]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]; nlinarith
  refine le_antisymm (spectralRadius_le_of_forall _ (by positivity) fun μ hμ => ?_) ?_
  · obtain ⟨v, hv, heig⟩ := hμ
    rw [wA2_eq, wA2Z_eq, map_intCast_map_ofReal] at heig
    have e0 := congrFun heig 0
    have e1 := congrFun heig 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, of_apply, cons_val_zero,
      cons_val_one, Pi.smul_apply, smul_eq_mul] at e0 e1
    push_cast at e0 e1
    have hp : μ ^ 2 + 3 * μ + 1 = 0 := by
      by_contra hne
      apply hv
      have h0 : (μ ^ 2 + 3 * μ + 1) * v 0 = 0 := by
        linear_combination (-(μ + 1)) * e0 + e1
      have h1 : (μ ^ 2 + 3 * μ + 1) * v 1 = 0 := by
        linear_combination (-(μ + 2)) * e1 + e0
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hne
      · exact (mul_eq_zero.mp h1).resolve_left hne
    have h5C : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast h5
    have hfac : (μ + ((3 + √5) / 2 : ℝ)) * (μ + ((3 - √5) / 2 : ℝ)) = 0 := by
      push_cast
      linear_combination hp - (1 / 4 : ℂ) * h5C
    rcases mul_eq_zero.mp hfac with h | h <;> rw [eq_neg_of_add_eq_zero_left h, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · have := norm_le_spectralRadius _ hev
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at this

private lemma principal_range {w : List (Fin n)} (hw : w = List.finRange n) :
    IsPrincipalWord w := by
  rw [hw]
  exact ⟨List.nodup_finRange n, List.mem_finRange⟩

/-- `Λ(A₂(+,-)) = (3 + √5) / 2`. -/
theorem minRadius_A2pm :
    minPrincipalSpectralRadius A2pmGraph.toReflectionSystem = (3 + √5) / 2 := by
  rw [← A2pm_radius, wA2]
  exact minPrincipalSpectralRadius_of_isAcyclic _ (simplyLaced_path_isAcyclic _)
    (principal_range (by decide))

/-- **Example 3.29** as printed: `A₃(+,+,-)` has signature `(2, 1, 0)`, so it is hyperbolic, and
`1 = Λ(A₃(+,+,-)) < Λ(A₂(+,-)) = (3 + √5) / 2`. -/
theorem example_3_29_minRadius :
    A3ppmGraph.toReflectionSystem.signature = (2, 1, 0) ∧
      A3ppmGraph.toReflectionSystem.signatureType = .hyperbolic ∧
      minPrincipalSpectralRadius A3ppmGraph.toReflectionSystem = 1 ∧
      minPrincipalSpectralRadius A2pmGraph.toReflectionSystem = (3 + √5) / 2 ∧
      minPrincipalSpectralRadius A3ppmGraph.toReflectionSystem <
        minPrincipalSpectralRadius A2pmGraph.toReflectionSystem := by
  have hB : A3ppmGraph.toBilinearForm = !![2, -1, 0; -1, 2, -1; 0, -1, -2] := by
    ext i j
    rw [A3ppmGraph, simplyLacedGraph_bilinearForm_apply]
    fin_cases i <;> fin_cases j <;> simp [pathAdj, Sign.toReal]
  have hsig : A3ppmGraph.toReflectionSystem.signature = (2, 1, 0) := by
    rw [MixedSignCoxeterGraph.rank3_mixed_signature A3ppmGraph ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩
      (by rw [hB, det_fin_three]; simp)]
    have hp : A3ppmGraph.toCosineGraph.posCount = 2 := by
      change (Finset.univ.filter fun i : Fin 3 =>
        (if i = 2 then Sign.neg else Sign.pos) = Sign.pos).card = 2
      decide
    have hn : A3ppmGraph.toCosineGraph.negCount = 1 := by
      change (Finset.univ.filter fun i : Fin 3 =>
        (if i = 2 then Sign.neg else Sign.pos) = Sign.neg).card = 1
      decide
    rw [hp, hn]
  have h3 : minPrincipalSpectralRadius A3ppmGraph.toReflectionSystem = 1 := by
    rw [← A3ppm_radius]
    exact minPrincipalSpectralRadius_of_isAcyclic _ (simplyLaced_path_isAcyclic _)
      (principal_range (by decide))
  refine ⟨hsig, ?_, h3, minRadius_A2pm, ?_⟩
  · rw [signatureType_eq_hyperbolic_iff]
    exact ⟨by norm_num, Or.inl hsig⟩
  · rw [h3, minRadius_A2pm]
    have := Real.sqrt_nonneg 5
    linarith

/-- **Remark 3.30** for `Λ` itself: along `A₂(+,-) ⊂ A₃(-,+,+) ⊂ A₄(-,+,+,+) ⊂ A₅(-,+,+,+,+)`
the minimum `Λ` goes down to `1`, up, and down again. -/
theorem remark_3_30_minRadius :
    minPrincipalSpectralRadius (AnegFirstGraph 3).toReflectionSystem = 1 ∧
      minPrincipalSpectralRadius (AnegFirstGraph 3).toReflectionSystem <
        minPrincipalSpectralRadius A2pmGraph.toReflectionSystem ∧
      minPrincipalSpectralRadius (AnegFirstGraph 3).toReflectionSystem <
        minPrincipalSpectralRadius (AnegFirstGraph 4).toReflectionSystem ∧
      minPrincipalSpectralRadius (AnegFirstGraph 5).toReflectionSystem <
        minPrincipalSpectralRadius (AnegFirstGraph 4).toReflectionSystem := by
  obtain ⟨-, h3, h4, h5⟩ := remark_3_30_oscillation
  have e3 : minPrincipalSpectralRadius (AnegFirstGraph 3).toReflectionSystem = spectralRadius wA3 :=
    minPrincipalSpectralRadius_of_isAcyclic _ (simplyLaced_path_isAcyclic _)
      (principal_range (by decide))
  have e4 : minPrincipalSpectralRadius (AnegFirstGraph 4).toReflectionSystem = spectralRadius wA4 :=
    minPrincipalSpectralRadius_of_isAcyclic _ (simplyLaced_path_isAcyclic _)
      (principal_range (by decide))
  have e5 : minPrincipalSpectralRadius (AnegFirstGraph 5).toReflectionSystem = spectralRadius wA5 :=
    minPrincipalSpectralRadius_of_isAcyclic _ (simplyLaced_path_isAcyclic _)
      (principal_range (by decide))
  rw [e3, e4, e5, h3, minRadius_A2pm]
  have := Real.sqrt_nonneg 5
  exact ⟨rfl, by linarith, by linarith, by linarith⟩

end MinimumRadius

end MixedSignCoxeter
