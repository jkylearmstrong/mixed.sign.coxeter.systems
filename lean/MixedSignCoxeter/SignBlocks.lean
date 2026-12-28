/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixedSignCoxeter.CosineGraph
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# Sign blocks: when the signs alone fix the signature

For a cosine graph (signs `±` on the nodes, cosines `c ∈ [-1, 1]` on the edges), this file
proves one general rigidity theorem and works out the rank-4 path, the rank-4 cycle and the
rank-5 cycle with it.

The key fact is a dimension count. If `vᵀ B v ≥ 0` for every `v` supported on a set `T` of
nodes, then `|T| + q ≤ n` (`q` = number of negative eigenvalues), and symmetrically for `≤ 0`.
A set of `+` nodes is such a set as soon as each of its nodes has same-sign cosine sum
`∑ |c(i, j)| ≤ 1` (weak diagonal dominance), in particular when each node has at most one
neighbour of its own sign. Applied to all `+` nodes and all `-` nodes at once this pins the
signature to `(#plus, #minus, 0)` whenever `det B ≠ 0`.

## Main results
* `ReflectionSystem.card_add_negEigenCount_le`, `card_add_posEigenCount_le`: a semidefinite
  coordinate block of size `|T|` bounds the opposite eigenvalue count by `n - |T|`.
* `CosineCoxeterGraph.signature_of_sameSignDominant`: **sign-block rigidity**. If every node's
  same-sign cosines satisfy `∑ |c| ≤ 1`, then `p ≤ #plus`, `q ≤ #minus`, and the signature is
  `(#plus, #minus, 0)` whenever `det B ≠ 0`. `sameSignDominant_of_matching`: this holds when the
  same-sign subgraph is a matching (every run of equal signs on a path or cycle has length at
  most `2`).
* `path_signature_of_runs_le_two`: a path of any length with no three consecutive equal signs
  has signature `(#plus, #minus, 0)` at every nondegenerate choice of cosines.
* `path_allPlus_negEigenCount_le`: an all-plus path on `n` nodes has at most `⌊n / 3⌋`
  negative eigenvalues, for all cosines in `[-1, 1]`.
* Rank-4 path, all six sign patterns: `path4_det`; `(+,+,+,+)` is `(4, 0, 0)` or `(3, 1, 0)`
  by the sign of `det B` (`path4_pppp_signature_of_det_pos/neg`); `(+,+,+,−)` is `(3, 1, 0)` or
  `(2, 2, 0)` (`path4_pppm_signature_of_det_neg/pos`); `(+,+,−,+)`, `(+,+,−,−)`, `(+,−,+,−)`,
  `(+,−,−,+)` are rigid off explicit degenerate sets (`path4_ppmp_signature`, ...).
* Rank-4 cycle: `cycle4_det`; `(+,+,−,−)` and `(+,−,+,−)` are rigid at `(2, 2, 0)`; the all-plus
  square takes `(4, 0, 0)`, `(3, 1, 0)` and `(2, 2, 0)` (`cycle4_pppp_signature_two`), unlike
  the all-plus path (`path4_pppp_negEigenCount_le_one`).
* Rank-5 cycle: `(−,−,+,+,+)` is not rigid (`cycle5_mmppp_not_rigid`: `(3, 2, 0)` and
  `(2, 3, 0)`), while `(−,+,−,+,+)` is (`cycle5_mpmpp_signature`).
* `nodeAddition_det`: adding a node multiplies `det B` by the Schur complement
  `2δ - uᵀ B⁻¹ u`.
-/

open Matrix

namespace ReflectionSystem

variable {n : ℕ}

/-- The dimension count behind every bound in this file: if the only vector supported on `T`
whose eigen-coordinates `y = Uᴴ v` vanish on `C` is `0`, then `|T| ≤ |C|`. -/
lemma card_le_of_coord_inj (S : ReflectionSystem n) (T C : Finset (Fin n))
    (h : ∀ v : Fin n → ℝ, (∀ i, i ∉ T → v i = 0) →
      (∀ i ∈ C, ((star (S.B_isHermitian.eigenvectorUnitary.1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        v) i = 0) → v = 0) :
    T.card ≤ C.card := by
  set U : Matrix (Fin n) (Fin n) ℝ := S.B_isHermitian.eigenvectorUnitary.1
  let ext : (T → ℝ) → (Fin n → ℝ) := fun x j => if hj : j ∈ T then x ⟨j, hj⟩ else 0
  let M : Matrix C T ℝ := fun i t => (star U) i.1 t.1
  have key : ∀ x : T → ℝ, ∀ i : C, (M *ᵥ x) i = ((star U) *ᵥ ext x) i.1 := by
    intro x i
    simp only [Matrix.mulVec, dotProduct, M, ext]
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => by simp [hj]),
      ← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun t _ => by simp [t.2]
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : ext x = 0 := by
      refine h _ (fun i hi => by simp [ext, hi]) fun i hi => ?_
      have := congr_fun hx ⟨i, hi⟩
      rw [Matrix.mulVecLin_apply, key] at this
      simpa using this
    ext t
    have := congr_fun h0 t.1
    simpa [ext, t.2] using this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using this

/-- If `vᵀ B v ≥ 0` for every `v` supported on `T`, then `|T| + q ≤ n`, where `q` is the number
of negative eigenvalues. -/
lemma card_add_negEigenCount_le (S : ReflectionSystem n) (T : Finset (Fin n))
    (h : ∀ v : Fin n → ℝ, (∀ i, i ∉ T → v i = 0) → 0 ≤ quadForm S.B v) :
    T.card + S.negEigenCount ≤ n := by
  set e := S.B_isHermitian.eigenvalues
  set U : Matrix (Fin n) (Fin n) ℝ := S.B_isHermitian.eigenvectorUnitary.1
  set C := Finset.univ.filter fun i => 0 ≤ e i
  have hC : C.card + S.negEigenCount = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => 0 ≤ e i)
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at this
    simpa [negEigenCount, C, e] using this
  have hTC : T.card ≤ C.card := by
    refine S.card_le_of_coord_inj T C fun v hv hc => ?_
    have hq := S.quadForm_eq_sum_eigenvalues_coord v
    have hterm : ∀ i ∈ Finset.univ, e i * ((star U) *ᵥ v) i ^ 2 ≤ 0 := by
      intro i _
      by_cases hi : 0 ≤ e i
      · rw [hc i (by simp [C, hi])]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hi)) (sq_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp
      (le_antisymm (Finset.sum_nonpos hterm) (hq ▸ h v hv))
    have hy : (star U) *ᵥ v = 0 := by
      ext i
      by_cases hi : 0 ≤ e i
      · exact hc i (by simp [C, hi])
      · have := hzero i (Finset.mem_univ i)
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd (le_of_eq h1.symm) hi
        · simpa using h1
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self S.B_isHermitian.eigenvectorUnitary
    calc v = U *ᵥ ((star U) *ᵥ v) := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      _ = 0 := by rw [hy, Matrix.mulVec_zero]
  omega

/-- If `vᵀ B v ≤ 0` for every `v` supported on `T`, then `|T| + p ≤ n`, where `p` is the number
of positive eigenvalues. -/
lemma card_add_posEigenCount_le (S : ReflectionSystem n) (T : Finset (Fin n))
    (h : ∀ v : Fin n → ℝ, (∀ i, i ∉ T → v i = 0) → quadForm S.B v ≤ 0) :
    T.card + S.posEigenCount ≤ n := by
  set e := S.B_isHermitian.eigenvalues
  set U : Matrix (Fin n) (Fin n) ℝ := S.B_isHermitian.eigenvectorUnitary.1
  set C := Finset.univ.filter fun i => e i ≤ 0
  have hC : C.card + S.posEigenCount = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => e i ≤ 0)
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at this
    simpa [posEigenCount, C, e] using this
  have hTC : T.card ≤ C.card := by
    refine S.card_le_of_coord_inj T C fun v hv hc => ?_
    have hq := S.quadForm_eq_sum_eigenvalues_coord v
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ e i * ((star U) *ᵥ v) i ^ 2 := by
      intro i _
      by_cases hi : e i ≤ 0
      · rw [hc i (by simp [C, hi])]; simp
      · exact mul_nonneg (le_of_lt (not_le.mp hi)) (sq_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp
      (le_antisymm (hq ▸ h v hv) (Finset.sum_nonneg hterm))
    have hy : (star U) *ᵥ v = 0 := by
      ext i
      by_cases hi : e i ≤ 0
      · exact hc i (by simp [C, hi])
      · have := hzero i (Finset.mem_univ i)
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd (le_of_eq h1) hi
        · simpa using h1
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self S.B_isHermitian.eigenvectorUnitary
    calc v = U *ᵥ ((star U) *ᵥ v) := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      _ = 0 := by rw [hy, Matrix.mulVec_zero]
  omega

end ReflectionSystem

namespace MixedSignCoxeter

namespace CosineCoxeterGraph

open ReflectionSystem

variable {n : ℕ}

private lemma cross_term_bound (c x y : ℝ) : -2 * c * x * y ≥ -(|c| * (x ^ 2 + y ^ 2)) := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; nlinarith [mul_nonneg hc (sq_nonneg (x - y))]
  · rw [abs_of_nonpos hc]; nlinarith [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (x + y))]

/-- **Same-sign dominance gives a semidefinite block.** Let `T` be a set of nodes of sign `+`
such that, for each `i ∈ T`, the cosines from `i` to the other nodes of `T` satisfy
`∑ |c(i, j)| ≤ 1`. Then `vᵀ B v ≥ 0` for every `v` supported on `T`. -/
theorem quadForm_nonneg_of_dominant (Γ : CosineCoxeterGraph n) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, Γ.sign i = Sign.pos)
    (hdom : ∀ i ∈ T, ∑ j ∈ T.erase i, |Γ.cosine i j| ≤ 1)
    (v : Fin n → ℝ) (hv : ∀ i, i ∉ T → v i = 0) :
    0 ≤ quadForm Γ.toBilinearForm v := by
  classical
  let w : Fin n → Fin n → ℝ := fun i j => if i ≠ j ∧ i ∈ T ∧ j ∈ T then |Γ.cosine i j| else 0
  have hw_symm : ∀ i j, w i j = w j i := by
    intro i j
    simp only [w, Γ.cosine_symm i j]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨Ne.symm h1.1, h1.2.2, h1.2.1⟩ h2
    · exact absurd ⟨Ne.symm h2.1, h2.2.2, h2.2.1⟩ h1
    · rfl
  have hrow : ∀ i ∈ T, ∑ j, w i j ≤ 1 := by
    intro i hi
    calc ∑ j, w i j = ∑ j ∈ T.erase i, |Γ.cosine i j| := by
          rw [← Finset.sum_subset (Finset.subset_univ (T.erase i))]
          · refine Finset.sum_congr rfl fun j hj => ?_
            obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
            simp [w, Ne.symm hji, hi, hjT]
          · intro j _ hj
            have h' : ¬ (i ≠ j ∧ i ∈ T ∧ j ∈ T) := by
              rintro ⟨h1, -, h3⟩
              exact hj (Finset.mem_erase.mpr ⟨Ne.symm h1, h3⟩)
            simp only [w, h', ↓reduceIte]
      _ ≤ 1 := hdom i hi
  -- pointwise lower bound
  let g : Fin n → Fin n → ℝ := fun i j =>
    (if i = j then 2 * v i ^ 2 else 0) - w i j * v i ^ 2 - w i j * v j ^ 2
  have hpt : ∀ i j, g i j ≤ v i * Γ.toBilinearForm i j * v j := by
    intro i j
    simp only [g, w, toBilinearForm, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ T
      · simp [hT i hi, Sign.toReal]; nlinarith
      · simp [hv i hi]
    · by_cases hiT : i ∈ T
      · by_cases hjT : j ∈ T
        · have h' : i ≠ j ∧ i ∈ T ∧ j ∈ T := ⟨hij, hiT, hjT⟩
          simp only [ne_eq, hij, not_false_eq_true, hiT, hjT, and_self, ↓reduceIte]
          have := cross_term_bound (Γ.cosine i j) (v i) (v j)
          nlinarith
        · have h' : ¬ (i ≠ j ∧ i ∈ T ∧ j ∈ T) := by tauto
          simp [hij, hjT, hv j hjT]
      · have h' : ¬ (i ≠ j ∧ i ∈ T ∧ j ∈ T) := by tauto
        simp [hij, hiT, hv i hiT]
  have hsum : ∑ i, ∑ j, g i j ≤ quadForm Γ.toBilinearForm v :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  have hg : ∑ i, ∑ j, g i j = ∑ i, v i ^ 2 * (2 - 2 * ∑ j, w i j) := by
    simp only [g, Finset.sum_sub_distrib]
    have h1 : ∑ i, ∑ j, w i j * v j ^ 2 = ∑ i, ∑ j, w i j * v i ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hw_symm]
    rw [h1]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnn : 0 ≤ ∑ i, v i ^ 2 * (2 - 2 * ∑ j, w i j) := by
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : i ∈ T
    · exact mul_nonneg (sq_nonneg _) (by linarith [hrow i hi])
    · simp [hv i hi]
  linarith

/-- The global sign flip: every node sign and every cosine changes sign, so `B ↦ -B`. -/
noncomputable def negate (Γ : CosineCoxeterGraph n) : CosineCoxeterGraph n where
  sign i := (Γ.sign i).flip
  cosine i j := -Γ.cosine i j
  cosine_symm i j := by rw [Γ.cosine_symm]
  neg_one_le_cosine i j := by linarith [Γ.cosine_le_one i j]
  cosine_le_one i j := by linarith [Γ.neg_one_le_cosine i j]

lemma negate_toBilinearForm (Γ : CosineCoxeterGraph n) :
    Γ.negate.toBilinearForm = -Γ.toBilinearForm := by
  ext i j
  by_cases hij : i = j <;> simp [toBilinearForm, negate, hij]

lemma quadForm_neg (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    quadForm (-B) v = -quadForm B v := by
  simp [quadForm, Finset.sum_neg_distrib]

/-- The `-` version of `quadForm_nonneg_of_dominant`: on a set `T` of nodes of sign `-` with
same-sign cosine sums `∑ |c(i, j)| ≤ 1`, the form is negative semidefinite. -/
theorem quadForm_nonpos_of_dominant (Γ : CosineCoxeterGraph n) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, Γ.sign i = Sign.neg)
    (hdom : ∀ i ∈ T, ∑ j ∈ T.erase i, |Γ.cosine i j| ≤ 1)
    (v : Fin n → ℝ) (hv : ∀ i, i ∉ T → v i = 0) :
    quadForm Γ.toBilinearForm v ≤ 0 := by
  have h := Γ.negate.quadForm_nonneg_of_dominant T
    (fun i hi => by simp [negate, hT i hi, Sign.flip])
    (fun i hi => by simpa [negate, abs_neg] using hdom i hi) v hv
  rw [negate_toBilinearForm, quadForm_neg] at h
  linarith

/-- The nodes of sign `s`. -/
def signNodes (Γ : CosineCoxeterGraph n) (s : Sign) : Finset (Fin n) :=
  Finset.univ.filter fun i => Γ.sign i = s

/-- **Bounds from a dominant same-sign set.** A set `T` of `+` nodes whose same-sign cosine sums
are at most `1` caps the number of negative eigenvalues at `n - |T|`, and a set of `-` nodes
with the same property caps the number of positive eigenvalues at `n - |T|`. -/
theorem negEigenCount_le_of_dominant (Γ : CosineCoxeterGraph n) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, Γ.sign i = Sign.pos)
    (hdom : ∀ i ∈ T, ∑ j ∈ T.erase i, |Γ.cosine i j| ≤ 1) :
    T.card + Γ.toReflectionSystem.negEigenCount ≤ n :=
  Γ.toReflectionSystem.card_add_negEigenCount_le T fun v hv =>
    Γ.quadForm_nonneg_of_dominant T hT hdom v hv

theorem posEigenCount_le_of_dominant (Γ : CosineCoxeterGraph n) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, Γ.sign i = Sign.neg)
    (hdom : ∀ i ∈ T, ∑ j ∈ T.erase i, |Γ.cosine i j| ≤ 1) :
    T.card + Γ.toReflectionSystem.posEigenCount ≤ n :=
  Γ.toReflectionSystem.card_add_posEigenCount_le T fun v hv =>
    Γ.quadForm_nonpos_of_dominant T hT hdom v hv

/-- The same-sign dominance condition: for every node `i`, the cosines from `i` to the other
nodes of its own sign satisfy `∑ |c(i, j)| ≤ 1`. It holds whenever every node has at most one
neighbour of its own sign (the same-sign subgraph is a matching). -/
def SameSignDominant (Γ : CosineCoxeterGraph n) : Prop :=
  ∀ i, ∑ j ∈ (Γ.signNodes (Γ.sign i)).erase i, |Γ.cosine i j| ≤ 1

/-- If at most one node of `S` has a nonzero cosine to `i`, the cosine sum over `S` is at
most `1`. -/
lemma sum_abs_cosine_le_one_of_unique (Γ : CosineCoxeterGraph n) (i : Fin n)
    (S : Finset (Fin n))
    (h : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → Γ.cosine i j ≠ 0 → Γ.cosine i k = 0) :
    ∑ j ∈ S, |Γ.cosine i j| ≤ 1 := by
  by_cases hex : ∃ j ∈ S, Γ.cosine i j ≠ 0
  · obtain ⟨j, hjS, hj⟩ := hex
    rw [Finset.sum_eq_single j]
    · exact abs_le.mpr ⟨Γ.neg_one_le_cosine i j, Γ.cosine_le_one i j⟩
    · intro k hkS hkj
      rw [h j hjS k hkS (Ne.symm hkj) hj, abs_zero]
    · intro hj'; exact absurd hjS hj'
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj => by rw [hex j hj, abs_zero]]
    norm_num

/-- **Same-sign matching.** If every node has at most one neighbour of its own sign (nonzero
cosine), the graph is same-sign dominant: the same-sign subgraph is a matching, and each of its
edges is a `2 × 2` block `[[2, -2c], [-2c, 2]]` with `|c| ≤ 1`. -/
theorem sameSignDominant_of_matching (Γ : CosineCoxeterGraph n)
    (h : ∀ i j k, j ≠ i → k ≠ i → j ≠ k → Γ.sign j = Γ.sign i → Γ.sign k = Γ.sign i →
      Γ.cosine i j ≠ 0 → Γ.cosine i k = 0) :
    Γ.SameSignDominant := by
  intro i
  refine Γ.sum_abs_cosine_le_one_of_unique i _ fun j hjS k hkS hjk hj => ?_
  obtain ⟨hki, hk⟩ := Finset.mem_erase.mp hkS
  obtain ⟨hji, hj'⟩ := Finset.mem_erase.mp hjS
  simp only [signNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hk hj'
  exact h i j k hji hki hjk hj' hk hj

/-- **Sign-block rigidity.** If the graph is same-sign dominant, then `B` has at most
`#plus` positive and at most `#minus` negative eigenvalues, whatever the cosines; and if
`det B ≠ 0` its signature is exactly `(#plus, #minus, 0)`. This contains the rank-3 mixed-sign
rigidity, the four rigid rank-4 path patterns and every rigid cycle pattern. -/
theorem signature_of_sameSignDominant (Γ : CosineCoxeterGraph n) (h : Γ.SameSignDominant) :
    Γ.toReflectionSystem.posEigenCount ≤ (Γ.signNodes Sign.pos).card ∧
      Γ.toReflectionSystem.negEigenCount ≤ (Γ.signNodes Sign.neg).card ∧
      (Γ.toBilinearForm.det ≠ 0 → Γ.toReflectionSystem.signature =
        ((Γ.signNodes Sign.pos).card, (Γ.signNodes Sign.neg).card, 0)) := by
  have hcard : (Γ.signNodes Sign.pos).card + (Γ.signNodes Sign.neg).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => Γ.sign i = Sign.pos)
    have hneg : (Finset.univ.filter fun i => ¬ Γ.sign i = Sign.pos) = Γ.signNodes Sign.neg := by
      ext i; cases h : Γ.sign i <;> simp [signNodes, h]
    rw [hneg] at this
    simpa [signNodes] using this
  have hdomS : ∀ s, ∀ i ∈ Γ.signNodes s, ∑ j ∈ (Γ.signNodes s).erase i, |Γ.cosine i j| ≤ 1 := by
    intro s i hi
    have hs : Γ.sign i = s := by simpa [signNodes] using hi
    simpa [hs] using h i
  have hn := Γ.negEigenCount_le_of_dominant (Γ.signNodes Sign.pos)
    (fun i hi => by simpa [signNodes] using hi) (hdomS Sign.pos)
  have hp := Γ.posEigenCount_le_of_dominant (Γ.signNodes Sign.neg)
    (fun i hi => by simpa [signNodes] using hi) (hdomS Sign.neg)
  refine ⟨by omega, by omega, fun hdet => ?_⟩
  have hz := Γ.toReflectionSystem.zeroEigenCount_eq_zero_of_det_ne_zero hdet
  have hsum := Γ.toReflectionSystem.signature_sum
  simp only [ReflectionSystem.signature]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-! ### Paths of any length -/

section Path

/-- The path `0 — 1 — ⋯ — (n - 1)` with node signs `sign` and cosine `c k` on the edge
`k — (k + 1)`. -/
noncomputable def path (sign : Fin n → Sign) (c : ℕ → ℝ) (hc : ∀ k, -1 ≤ c k ∧ c k ≤ 1) :
    CosineCoxeterGraph n where
  sign := sign
  cosine i j := if j.val = i.val + 1 then c i.val else if i.val = j.val + 1 then c j.val else 0
  cosine_symm i j := by split_ifs <;> first | rfl | omega
  neg_one_le_cosine i j := by split_ifs <;> first | exact (hc _).1 | norm_num
  cosine_le_one i j := by split_ifs <;> first | exact (hc _).2 | norm_num

variable (sign : Fin n → Sign) (c : ℕ → ℝ) (hc : ∀ k, -1 ≤ c k ∧ c k ≤ 1)

lemma path_cosine_ne_zero {i j : Fin n} (h : (path sign c hc).cosine i j ≠ 0) :
    j.val = i.val + 1 ∨ i.val = j.val + 1 := by
  simp only [path] at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl h

/-- **Rigid paths.** If no three consecutive nodes of a path have the same sign (every maximal
run of equal signs has length at most `2`), the path is same-sign dominant. So its signature
is `(#plus, #minus, 0)` at every nondegenerate choice of cosines in `[-1, 1]`. -/
theorem path_sameSignDominant
    (hrun : ∀ a b d : Fin n, b.val = a.val + 1 → d.val = b.val + 1 →
      ¬ (sign a = sign b ∧ sign b = sign d)) :
    (path sign c hc).SameSignDominant := by
  apply sameSignDominant_of_matching
  intro i j k hji hki hjk hj hk hcj
  by_contra hck
  simp only [path] at hj hk
  rcases path_cosine_ne_zero sign c hc hcj with h1 | h1 <;>
    rcases path_cosine_ne_zero sign c hc hck with h2 | h2
  · exact hjk (Fin.ext (by omega))
  · exact hrun k i j (by omega) (by omega) ⟨hk, hj.symm⟩
  · exact hrun j i k (by omega) (by omega) ⟨hj, hk.symm⟩
  · exact hjk (Fin.ext (by omega))

/-- The rigid-path signature: no three consecutive equal signs and `det B ≠ 0` give signature
`(#plus, #minus, 0)`. -/
theorem path_signature_of_runs_le_two
    (hrun : ∀ a b d : Fin n, b.val = a.val + 1 → d.val = b.val + 1 →
      ¬ (sign a = sign b ∧ sign b = sign d))
    (hdet : (path sign c hc).toBilinearForm.det ≠ 0) :
    (path sign c hc).toReflectionSystem.signature =
      ((path sign c hc).signNodes Sign.pos |>.card, (path sign c hc).signNodes Sign.neg |>.card,
        0) :=
  ((path sign c hc).signature_of_sameSignDominant
    (path_sameSignDominant sign c hc hrun)).2.2 hdet

private lemma card_filter_mod_three_eq_two :
    (Finset.univ.filter fun i : Fin n => i.val % 3 = 2).card = n / 3 := by
  have hmap : (Finset.univ.filter fun i : Fin n => i.val % 3 = 2).map Fin.valEmbedding =
      (Finset.range n).filter (fun x => x % 3 = 2) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, h, rfl⟩
  have hcount := Nat.count_modEq_card n (by norm_num : 0 < 3) 2
  rw [Nat.count_eq_card_filter_range] at hcount
  have hpred : (Finset.range n).filter (fun x => x ≡ 2 [MOD 3]) =
      (Finset.range n).filter (fun x => x % 3 = 2) :=
    Finset.filter_congr fun x _ => by simp [Nat.ModEq]
  rw [hpred] at hcount
  rw [← Finset.card_map, hmap, hcount]
  have : ¬ 2 % 3 < n % 3 := by omega
  simp [this]

/-- **The all-plus ceiling.** An all-plus path on `n` nodes has at most `⌊n / 3⌋` negative
eigenvalues, for every choice of cosines in `[-1, 1]`: the nodes `i` with `i % 3 ≠ 2` form
runs of length at most `2`, so `B` is positive semidefinite on them. -/
theorem path_allPlus_negEigenCount_le (hpos : ∀ i, sign i = Sign.pos) :
    (path sign c hc).toReflectionSystem.negEigenCount ≤ n / 3 := by
  set T := Finset.univ.filter fun i : Fin n => i.val % 3 ≠ 2
  have hT : T.card + n / 3 = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin n => i.val % 3 ≠ 2)
    simp only [not_not, Finset.card_univ, Fintype.card_fin] at this
    rw [card_filter_mod_three_eq_two] at this
    exact this
  have hdom : ∀ i ∈ T, ∑ j ∈ T.erase i, |(path sign c hc).cosine i j| ≤ 1 := by
    intro i hi
    refine (path sign c hc).sum_abs_cosine_le_one_of_unique i _ fun j hj k hk hjk hcj => ?_
    by_contra hck
    have hi' : i.val % 3 ≠ 2 := by simpa [T] using hi
    have hj' : j.val % 3 ≠ 2 := by simpa [T] using (Finset.mem_erase.mp hj).2
    have hk' : k.val % 3 ≠ 2 := by simpa [T] using (Finset.mem_erase.mp hk).2
    rcases path_cosine_ne_zero sign c hc hcj with h1 | h1 <;>
      rcases path_cosine_ne_zero sign c hc hck with h2 | h2
    · exact hjk (Fin.ext (by omega))
    · omega
    · omega
    · exact hjk (Fin.ext (by omega))
  have := (path sign c hc).negEigenCount_le_of_dominant T (fun i _ => hpos i) hdom
  omega

end Path

/-! ### The rank-4 path: all six sign patterns -/

section Path4

variable (a b c : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)

/-- The determinant of the rank-4 path, for any signs `δᵢ`:
`det B = 16 (δ₀δ₁δ₂δ₃ - δ₂δ₃ a² - δ₀δ₃ b² - δ₀δ₁ c² + a² c²)`. -/
theorem path4_det (sign : Fin 4 → Sign) :
    (path4 sign a b c ha hb hc).toBilinearForm.det =
      16 * ((sign 0).toReal * (sign 1).toReal * (sign 2).toReal * (sign 3).toReal
        - (sign 2).toReal * (sign 3).toReal * a ^ 2 - (sign 0).toReal * (sign 3).toReal * b ^ 2
        - (sign 0).toReal * (sign 1).toReal * c ^ 2 + a ^ 2 * c ^ 2) := by
  simp [path4, toBilinearForm, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end Path4

/-! ### The rank-4 cycle -/

section Cycle4

/-- The 4-cycle `0 — 1 — 2 — 3 — 0` with cosines `a, b, c, d` on its edges. -/
noncomputable def cycle4 (sign : Fin 4 → Sign) (a b c d : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1) :
    CosineCoxeterGraph 4 where
  sign := sign
  cosine := fun i j => !![0, a, 0, d; a, 0, b, 0; 0, b, 0, c; d, 0, c, 0] i j
  cosine_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  neg_one_le_cosine i j := by fin_cases i <;> fin_cases j <;> simp <;> linarith
  cosine_le_one i j := by fin_cases i <;> fin_cases j <;> simp <;> linarith

variable (a b c d : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
  (hd : -1 ≤ d ∧ d ≤ 1)

/-- The determinant of the rank-4 cycle: the path determinant plus the cycle terms,
`det B = 16 (δ₀δ₁δ₂δ₃ - δ₂δ₃ a² - δ₀δ₃ b² - δ₀δ₁ c² - δ₁δ₂ d² + a²c² + b²d² - 2abcd)`. -/
theorem cycle4_det (sign : Fin 4 → Sign) :
    (cycle4 sign a b c d ha hb hc hd).toBilinearForm.det =
      16 * ((sign 0).toReal * (sign 1).toReal * (sign 2).toReal * (sign 3).toReal
        - (sign 2).toReal * (sign 3).toReal * a ^ 2 - (sign 0).toReal * (sign 3).toReal * b ^ 2
        - (sign 0).toReal * (sign 1).toReal * c ^ 2 - (sign 1).toReal * (sign 2).toReal * d ^ 2
        + a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 - 2 * a * b * c * d) := by
  simp [cycle4, toBilinearForm, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end Cycle4

/-! ### The rank-4 path: all six sign patterns -/

section Path4Patterns

/-- The six sign patterns of the rank-4 path, up to reversal and the global sign flip. -/
def pppp : Fin 4 → Sign := ![Sign.pos, Sign.pos, Sign.pos, Sign.pos]
def ppmp : Fin 4 → Sign := ![Sign.pos, Sign.pos, Sign.neg, Sign.pos]
def ppmm : Fin 4 → Sign := ![Sign.pos, Sign.pos, Sign.neg, Sign.neg]
def pmpm : Fin 4 → Sign := ![Sign.pos, Sign.neg, Sign.pos, Sign.neg]
def pmmp : Fin 4 → Sign := ![Sign.pos, Sign.neg, Sign.neg, Sign.pos]

variable (a b c : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)

/-- Nodes `0` and `2` of a path are not adjacent, so two `+` signs there give a positive
definite plane and at least two positive eigenvalues. -/
lemma path4_two_le_pos (sign : Fin 4 → Sign) (h0 : sign 0 = Sign.pos) (h2 : sign 2 = Sign.pos) :
    2 ≤ (path4 sign a b c ha hb hc).toReflectionSystem.posEigenCount := by
  refine ReflectionSystem.two_le_posEigenCount_of_plane _ (Pi.single 0 1) (Pi.single 2 1)
    fun α β hαβ => ?_
  simp only [quadForm, Fin.sum_univ_four, toReflectionSystem_B, toBilinearForm,
    Matrix.of_apply, path4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp [h0, h2, Sign.toReal]
  rcases hαβ with h | h
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg β]
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg α]

private lemma sig_of_counts (S : ReflectionSystem 4) {p q : ℕ} (hpq : p + q = 4)
    (hz : S.zeroEigenCount = 0) (hq : S.negEigenCount = q) : S.signature = (p, q, 0) := by
  have hsum := S.signature_sum
  simp only [ReflectionSystem.signature]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- `(+, +, +, +)`: `det B = 16 ((1 - a²)(1 - c²) - b²)`. -/
lemma path4_pppp_det : (path4 pppp a b c ha hb hc).toBilinearForm.det =
    16 * ((1 - a ^ 2) * (1 - c ^ 2) - b ^ 2) := by
  rw [path4_det]; simp [pppp, Sign.toReal]; ring

/-- `(+, +, +, +)` is positive definite exactly where `b² < (1 - a²)(1 - c²)`: signature
`(4, 0, 0)` there. -/
theorem path4_pppp_signature_of_det_pos (h : 0 < (path4 pppp a b c ha hb hc).toBilinearForm.det) :
    (path4 pppp a b c ha hb hc).toReflectionSystem.signature = (4, 0, 0) := by
  set Γ := path4 pppp a b c ha hb hc
  rw [path4_pppp_det] at h
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hab : a ^ 2 + b ^ 2 ≤ 1 := by nlinarith [mul_nonneg h1 (sq_nonneg c)]
  -- `B` is positive semidefinite on the first three nodes (the rank-3 disk).
  have hpsd : ∀ v : Fin 4 → ℝ, (∀ i, i ∉ ({0, 1, 2} : Finset (Fin 4)) → v i = 0) →
      0 ≤ quadForm Γ.toReflectionSystem.B v := by
    intro v hv
    have h3 : v 3 = 0 := hv 3 (by decide)
    simp only [quadForm, Fin.sum_univ_four, toReflectionSystem_B, toBilinearForm,
      Matrix.of_apply, Γ, path4, pppp]
    simp [Sign.toReal, h3]
    nlinarith [sq_nonneg (v 0 - a * v 1), sq_nonneg (v 2 - b * v 1),
      mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (v 1))]
  have hle := Γ.toReflectionSystem.card_add_negEigenCount_le _ hpsd
  have hev := Γ.toReflectionSystem.even_negEigenCount_of_det_pos (by
    rw [toReflectionSystem_B, path4_pppp_det]; exact h)
  have hz := Γ.toReflectionSystem.zeroEigenCount_eq_zero_of_det_ne_zero (by
    rw [toReflectionSystem_B, path4_pppp_det]; exact h.ne')
  have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  obtain ⟨k, hk⟩ := hev
  exact sig_of_counts _ (by norm_num) hz (by omega)

/-- `(+, +, +, +)` outside the disk: signature `(3, 1, 0)`. -/
theorem path4_pppp_signature_of_det_neg (h : (path4 pppp a b c ha hb hc).toBilinearForm.det < 0) :
    (path4 pppp a b c ha hb hc).toReflectionSystem.signature = (3, 1, 0) := by
  set S := (path4 pppp a b c ha hb hc).toReflectionSystem
  have hp : 2 ≤ S.posEigenCount := path4_two_le_pos a b c ha hb hc pppp rfl rfl
  have hodd := S.odd_negEigenCount_of_det_neg h
  have hz := S.zeroEigenCount_eq_zero_of_det_ne_zero h.ne
  have hsum := S.signature_sum
  obtain ⟨k, hk⟩ := hodd
  exact sig_of_counts _ (by norm_num) hz (by omega)

/-- `(+, +, +, −)`: `det B = 16 (b² - (1 - a²)(1 + c²))`. -/
lemma path4_pppm_det : (path4 plusPlusPlusMinus a b c ha hb hc).toBilinearForm.det =
    16 * (b ^ 2 - (1 - a ^ 2) * (1 + c ^ 2)) := by
  rw [path4_det]; simp [plusPlusPlusMinus, Sign.toReal]; ring

/-- `(+, +, +, −)` where `b² < (1 - a²)(1 + c²)`: signature `(3, 1, 0)`. -/
theorem path4_pppm_signature_of_det_neg
    (h : (path4 plusPlusPlusMinus a b c ha hb hc).toBilinearForm.det < 0) :
    (path4 plusPlusPlusMinus a b c ha hb hc).toReflectionSystem.signature = (3, 1, 0) := by
  set S := (path4 plusPlusPlusMinus a b c ha hb hc).toReflectionSystem
  have hp : 2 ≤ S.posEigenCount := path4_two_le_pos a b c ha hb hc plusPlusPlusMinus rfl rfl
  have hodd := S.odd_negEigenCount_of_det_neg h
  have hz := S.zeroEigenCount_eq_zero_of_det_ne_zero h.ne
  have hsum := S.signature_sum
  obtain ⟨k, hk⟩ := hodd
  exact sig_of_counts _ (by norm_num) hz (by omega)

/-- `(+, +, +, −)` where `b² > (1 - a²)(1 + c²)`: signature `(2, 2, 0)`. -/
theorem path4_pppm_signature_of_det_pos
    (h : 0 < (path4 plusPlusPlusMinus a b c ha hb hc).toBilinearForm.det) :
    (path4 plusPlusPlusMinus a b c ha hb hc).toReflectionSystem.signature = (2, 2, 0) := by
  set S := (path4 plusPlusPlusMinus a b c ha hb hc).toReflectionSystem
  have hp : 2 ≤ S.posEigenCount := path4_two_le_pos a b c ha hb hc plusPlusPlusMinus rfl rfl
  have hn : 1 ≤ S.negEigenCount := S.one_le_negEigenCount_of_quadForm_neg (v := Pi.single 3 1)
    (by rw [quadForm_single]; simp [S, path4, toBilinearForm, plusPlusPlusMinus, Sign.toReal])
  have hev := S.even_negEigenCount_of_det_pos h
  have hz := S.zeroEigenCount_eq_zero_of_det_ne_zero h.ne'
  have hsum := S.signature_sum
  obtain ⟨k, hk⟩ := hev
  exact sig_of_counts _ (by norm_num) hz (by omega)

/-- `(+, +, −, +)` is same-sign dominant. -/
lemma path4_ppmp_dominant : (path4 ppmp a b c ha hb hc).SameSignDominant :=
  sameSignDominant_of_matching _ (by
    intro i j k hji hki hjk hj hk hcj
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [path4, ppmp])

lemma path4_ppmm_dominant : (path4 ppmm a b c ha hb hc).SameSignDominant :=
  sameSignDominant_of_matching _ (by
    intro i j k hji hki hjk hj hk hcj
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [path4, ppmm])

lemma path4_pmpm_dominant : (path4 pmpm a b c ha hb hc).SameSignDominant :=
  sameSignDominant_of_matching _ (by
    intro i j k hji hki hjk hj hk hcj
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [path4, pmpm])

lemma path4_pmmp_dominant : (path4 pmmp a b c ha hb hc).SameSignDominant :=
  sameSignDominant_of_matching _ (by
    intro i j k hji hki hjk hj hk hcj
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [path4, pmmp])

end Path4Patterns

section Path4Rigid

variable (a b c : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)

/-- `(+, +, −, +)`: `det B = -16 ((1 - a²)(1 + c²) + b²) ≤ 0`, zero only on the two lines
`a = ±1, b = 0`; everywhere else the signature is `(3, 1, 0)`. -/
theorem path4_ppmp_signature (h : ¬ (a ^ 2 = 1 ∧ b = 0)) :
    (path4 ppmp a b c ha hb hc).toReflectionSystem.signature = (3, 1, 0) := by
  have hdet : (path4 ppmp a b c ha hb hc).toBilinearForm.det ≠ 0 := by
    rw [path4_det]; simp only [ppmp, Sign.toReal]; simp
    intro h0
    have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    apply h; constructor <;> nlinarith [mul_nonneg h1 (sq_nonneg c), sq_nonneg b]
  have := ((path4 ppmp a b c ha hb hc).signature_of_sameSignDominant
    (path4_ppmp_dominant a b c ha hb hc)).2.2 hdet
  rw [this]; rfl

/-- `(+, +, −, −)`: `det B = 16 ((1 - a²)(1 - c²) + b²) ≥ 0`, zero only where `b = 0` and
`a = ±1` or `c = ±1`; everywhere else the signature is `(2, 2, 0)`. -/
theorem path4_ppmm_signature (h : ¬ (b = 0 ∧ (a ^ 2 = 1 ∨ c ^ 2 = 1))) :
    (path4 ppmm a b c ha hb hc).toReflectionSystem.signature = (2, 2, 0) := by
  have hdet : (path4 ppmm a b c ha hb hc).toBilinearForm.det ≠ 0 := by
    rw [path4_det]; simp only [ppmm, Sign.toReal]; simp
    intro h0
    have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hb0 : b ^ 2 = 0 := by nlinarith [mul_nonneg h1 h2, sq_nonneg b]
    have hp : (1 - a ^ 2) * (1 - c ^ 2) = 0 := by nlinarith [mul_nonneg h1 h2, sq_nonneg b]
    apply h
    refine ⟨by simpa using hb0, ?_⟩
    rcases mul_eq_zero.mp hp with h3 | h3
    · left; linarith
    · right; linarith
  have := ((path4 ppmm a b c ha hb hc).signature_of_sameSignDominant
    (path4_ppmm_dominant a b c ha hb hc)).2.2 hdet
  rw [this]; rfl

/-- `(+, −, +, −)`: `det B = 16 ((1 + a²)(1 + c²) + b²) ≥ 16`, never zero; the signature is
`(2, 2, 0)` for every choice of cosines. -/
theorem path4_pmpm_signature :
    (path4 pmpm a b c ha hb hc).toReflectionSystem.signature = (2, 2, 0) := by
  have hdet : (path4 pmpm a b c ha hb hc).toBilinearForm.det ≠ 0 := by
    rw [path4_det]; simp only [pmpm, Sign.toReal]; simp
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, mul_nonneg (sq_nonneg a) (sq_nonneg c)]
  have := ((path4 pmpm a b c ha hb hc).signature_of_sameSignDominant
    (path4_pmpm_dominant a b c ha hb hc)).2.2 hdet
  rw [this]; rfl

/-- `(+, −, −, +)`: `det B = 16 ((1 + a²)(1 + c²) - b²)`, zero only at the two points
`(0, ±1, 0)`; everywhere else the signature is `(2, 2, 0)`. -/
theorem path4_pmmp_signature (h : ¬ (a = 0 ∧ c = 0 ∧ b ^ 2 = 1)) :
    (path4 pmmp a b c ha hb hc).toReflectionSystem.signature = (2, 2, 0) := by
  have hdet : (path4 pmmp a b c ha hb hc).toBilinearForm.det ≠ 0 := by
    rw [path4_det]; simp only [pmmp, Sign.toReal]; simp
    intro h0
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have ha0 : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, mul_nonneg (sq_nonneg a) (sq_nonneg c)]
    have hc0 : c ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, mul_nonneg (sq_nonneg a) (sq_nonneg c)]
    apply h
    refine ⟨by simpa using ha0, by simpa using hc0, ?_⟩
    nlinarith [sq_nonneg a, sq_nonneg c, mul_nonneg (sq_nonneg a) (sq_nonneg c)]
  have := ((path4 pmmp a b c ha hb hc).signature_of_sameSignDominant
    (path4_pmmp_dominant a b c ha hb hc)).2.2 hdet
  rw [this]; rfl

/-- The all-plus rank-4 path never has two negative eigenvalues: the nodes `0, 1, 3` are
same-sign dominant. (Compare `cycle4_pppp_signature_two`: the all-plus 4-cycle does.) -/
theorem path4_pppp_negEigenCount_le_one :
    (path4 pppp a b c ha hb hc).toReflectionSystem.negEigenCount ≤ 1 := by
  have := (path4 pppp a b c ha hb hc).negEigenCount_le_of_dominant {0, 1, 3}
    (fun i _ => by fin_cases i <;> rfl) (by
      intro i hi
      refine sum_abs_cosine_le_one_of_unique _ i _ fun j hj k hk hjk hcj => ?_
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [path4])
  have hcard : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
  omega

end Path4Rigid

section Cycle4Patterns

variable (a b c d : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
  (hd : -1 ≤ d ∧ d ≤ 1)

/-- The square `(+, +, −, −)`: same-sign dominant, `det B ≥ 0`, and the signature is
`(2, 2, 0)` wherever `det B ≠ 0`. -/
theorem cycle4_ppmm_signature (hdet : (cycle4 ppmm a b c d ha hb hc hd).toBilinearForm.det ≠ 0) :
    (cycle4 ppmm a b c d ha hb hc hd).toReflectionSystem.signature = (2, 2, 0) := by
  have hdom : (cycle4 ppmm a b c d ha hb hc hd).SameSignDominant :=
    sameSignDominant_of_matching _ (by
      intro i j k hji hki hjk hj hk hcj
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cycle4, ppmm])
  rw [((cycle4 ppmm a b c d ha hb hc hd).signature_of_sameSignDominant hdom).2.2 hdet]; rfl

lemma cycle4_ppmm_det_nonneg : 0 ≤ (cycle4 ppmm a b c d ha hb hc hd).toBilinearForm.det := by
  rw [cycle4_det]; simp only [ppmm, Sign.toReal]; simp
  have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h3 : 0 ≤ 1 - (a * c) ^ 2 := by nlinarith [mul_nonneg h1 h2]
  nlinarith [mul_nonneg h1 h2, sq_nonneg (b - a * c * d), mul_nonneg h3 (sq_nonneg d),
    sq_nonneg (b * d)]

/-- The alternating square `(+, −, +, −)`:
`det B = 16 (1 + a² + b² + c² + d² + (ac - bd)²) ≥ 16`, so the signature is `(2, 2, 0)`
for every choice of cosines. -/
theorem cycle4_pmpm_signature :
    (cycle4 pmpm a b c d ha hb hc hd).toReflectionSystem.signature = (2, 2, 0) := by
  have hdet : (cycle4 pmpm a b c d ha hb hc hd).toBilinearForm.det ≠ 0 := by
    rw [cycle4_det]; simp only [pmpm, Sign.toReal]; simp
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg (a * c - b * d)]
  have hdom : (cycle4 pmpm a b c d ha hb hc hd).SameSignDominant :=
    sameSignDominant_of_matching _ (by
      intro i j k hji hki hjk hj hk hcj
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cycle4, pmpm])
  rw [((cycle4 pmpm a b c d ha hb hc hd).signature_of_sameSignDominant hdom).2.2 hdet]; rfl

end Cycle4Patterns

section Cycle4AllPlus

private lemma cycle4_two_le_pos (sign : Fin 4 → Sign) (a b c d : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (h0 : sign 0 = Sign.pos) (h2 : sign 2 = Sign.pos) :
    2 ≤ (cycle4 sign a b c d ha hb hc hd).toReflectionSystem.posEigenCount := by
  refine ReflectionSystem.two_le_posEigenCount_of_plane _ (Pi.single 0 1) (Pi.single 2 1)
    fun α β hαβ => ?_
  simp only [quadForm, Fin.sum_univ_four, toReflectionSystem_B, toBilinearForm,
    Matrix.of_apply, cycle4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp [h0, h2, Sign.toReal]
  rcases hαβ with h | h
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg β]
  · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg α]

/-- The all-plus square at cosines `(1/10, 1/10, 1/10, 1/10)`. -/
noncomputable def square₁ : CosineCoxeterGraph 4 :=
  cycle4 pppp (1 / 10) (1 / 10) (1 / 10) (1 / 10) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- The all-plus square at cosines `(9/10, 9/10, 1/10, 1/10)`. -/
noncomputable def square₂ : CosineCoxeterGraph 4 :=
  cycle4 pppp (9 / 10) (9 / 10) (1 / 10) (1 / 10) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- The all-plus square at cosines `(1, 1, 1, -1)`. -/
noncomputable def square₃ : CosineCoxeterGraph 4 :=
  cycle4 pppp 1 1 1 (-1) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

theorem square₁_signature : square₁.toReflectionSystem.signature = (4, 0, 0) := by
  set S := square₁.toReflectionSystem
  have hdet : S.B.det = 384 / 25 := by
    rw [toReflectionSystem_B, square₁, cycle4_det]; simp [pppp, Sign.toReal]; norm_num
  have hpsd : ∀ v : Fin 4 → ℝ, (∀ i, i ∉ ({0, 1, 2} : Finset (Fin 4)) → v i = 0) →
      0 ≤ quadForm S.B v := by
    intro v hv
    have h3 : v 3 = 0 := hv 3 (by decide)
    simp only [quadForm, Fin.sum_univ_four, toReflectionSystem_B, toBilinearForm,
      Matrix.of_apply, S, square₁, cycle4, pppp]
    simp [Sign.toReal, h3]
    nlinarith [sq_nonneg (v 0 - v 1 / 10), sq_nonneg (v 2 - v 1 / 10), sq_nonneg (v 1)]
  have hle := S.card_add_negEigenCount_le _ hpsd
  have hev := S.even_negEigenCount_of_det_pos (by rw [hdet]; norm_num)
  have hz := S.zeroEigenCount_eq_zero_of_det_ne_zero (by rw [hdet]; norm_num)
  have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  obtain ⟨k, hk⟩ := hev
  exact sig_of_counts _ (by norm_num) hz (by omega)

theorem square₂_signature : square₂.toReflectionSystem.signature = (3, 1, 0) := by
  set S := square₂.toReflectionSystem
  have hdet : S.B.det = -256 / 25 := by
    rw [toReflectionSystem_B, square₂, cycle4_det]; simp [pppp, Sign.toReal]; norm_num
  have hp : 2 ≤ S.posEigenCount := cycle4_two_le_pos _ _ _ _ _ _ _ _ _ rfl rfl
  have hodd := S.odd_negEigenCount_of_det_neg (by rw [hdet]; norm_num)
  have hz := S.zeroEigenCount_eq_zero_of_det_ne_zero (by rw [hdet]; norm_num)
  have hsum := S.signature_sum
  obtain ⟨k, hk⟩ := hodd
  exact sig_of_counts _ (by norm_num) hz (by omega)

theorem square₃_signature : square₃.toReflectionSystem.signature = (2, 2, 0) := by
  set S := square₃.toReflectionSystem
  have hdet : S.B.det = 16 := by
    rw [toReflectionSystem_B, square₃, cycle4_det]; simp [pppp, Sign.toReal]; norm_num
  have hp : 2 ≤ S.posEigenCount := cycle4_two_le_pos _ _ _ _ _ _ _ _ _ rfl rfl
  have hn : 1 ≤ S.negEigenCount := S.one_le_negEigenCount_of_quadForm_neg (v := ![1, 1, 1, 0])
    (by simp [S, square₃, quadForm, Fin.sum_univ_four, toBilinearForm, cycle4, pppp,
      Sign.toReal])
  have hev := S.even_negEigenCount_of_det_pos (by rw [hdet]; norm_num)
  have hz := S.zeroEigenCount_eq_zero_of_det_ne_zero (by rw [hdet]; norm_num)
  have hsum := S.signature_sum
  obtain ⟨k, hk⟩ := hev
  exact sig_of_counts _ (by norm_num) hz (by omega)

/-- **The all-plus square takes three signatures**: `(4, 0, 0)`, `(3, 1, 0)` and `(2, 2, 0)`.
The closing edge lets the cycle reach two negative eigenvalues at rank 4, which the all-plus
path never does (`path4_pppp_negEigenCount_le_one`). -/
theorem cycle4_pppp_signature_two :
    square₁.toReflectionSystem.signature = (4, 0, 0) ∧
      square₂.toReflectionSystem.signature = (3, 1, 0) ∧
      square₃.toReflectionSystem.signature = (2, 2, 0) :=
  ⟨square₁_signature, square₂_signature, square₃_signature⟩

end Cycle4AllPlus

/-! ### The pentagon: the drawn pattern `(−, −, +, +, +)` changes at rank 5 -/

section Cycle5

/-- The 5-cycle `0 — 1 — 2 — 3 — 4 — 0` with cosines `a, b, c, d, e` on its edges. -/
noncomputable def cycle5 (sign : Fin 5 → Sign) (a b c d e : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1) (he : -1 ≤ e ∧ e ≤ 1) :
    CosineCoxeterGraph 5 where
  sign := sign
  cosine := fun i j =>
    !![0, a, 0, 0, e; a, 0, b, 0, 0; 0, b, 0, c, 0; 0, 0, c, 0, d; e, 0, 0, d, 0] i j
  cosine_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  neg_one_le_cosine i j := by fin_cases i <;> fin_cases j <;> simp <;> linarith
  cosine_le_one i j := by fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Two adjacent minuses: `(−, −, +, +, +)`. -/
def mmppp : Fin 5 → Sign := ![Sign.neg, Sign.neg, Sign.pos, Sign.pos, Sign.pos]
/-- Separated minuses: `(−, +, −, +, +)`. -/
def mpmpp : Fin 5 → Sign := ![Sign.neg, Sign.pos, Sign.neg, Sign.pos, Sign.pos]

/-- `(−, −, +, +, +)` at cosines all `1/10`. -/
noncomputable def pentagon₁ : CosineCoxeterGraph 5 :=
  cycle5 mmppp (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩

/-- `(−, −, +, +, +)` at cosines `(1/10, 1/10, 9/10, 9/10, 1/10)`: the plus block `2 — 3 — 4`
is past the rank-3 disk. -/
noncomputable def pentagon₂ : CosineCoxeterGraph 5 :=
  cycle5 mmppp (1 / 10) (1 / 10) (9 / 10) (9 / 10) (1 / 10) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩

lemma pentagon₁_det : pentagon₁.toBilinearForm.det = 99008 / 3125 := by
  simp [pentagon₁, cycle5, toBilinearForm, mmppp, Sign.toReal, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove]
  norm_num

lemma pentagon₂_det : pentagon₂.toBilinearForm.det = -61152 / 3125 := by
  simp [pentagon₂, cycle5, toBilinearForm, mmppp, Sign.toReal, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove]
  norm_num

private lemma sig_of_counts5 (S : ReflectionSystem 5) {p q : ℕ} (hpq : p + q = 5)
    (hz : S.zeroEigenCount = 0) (hq : S.negEigenCount = q) : S.signature = (p, q, 0) := by
  have hsum := S.signature_sum
  simp only [ReflectionSystem.signature]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> omega

/-- For `(−, −, +, +, +)` with any cosines: nodes `2` and `4` are `+` and not adjacent, so
`p ≥ 2`; the minus pair `0 — 1` is a negative semidefinite block, so `p ≤ 3`. -/
private lemma cycle5_mmppp_pos_bounds (a b c d e : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1) (he : -1 ≤ e ∧ e ≤ 1) :
    2 ≤ (cycle5 mmppp a b c d e ha hb hc hd he).toReflectionSystem.posEigenCount ∧
      (cycle5 mmppp a b c d e ha hb hc hd he).toReflectionSystem.posEigenCount ≤ 3 := by
  constructor
  · refine ReflectionSystem.two_le_posEigenCount_of_plane _ (Pi.single 2 1) (Pi.single 4 1)
      fun α β hαβ => ?_
    simp only [quadForm, Fin.sum_univ_five, toReflectionSystem_B, toBilinearForm,
      Matrix.of_apply, cycle5, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp [mmppp, Sign.toReal]
    rcases hαβ with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg β]
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg α]
  · have := (cycle5 mmppp a b c d e ha hb hc hd he).posEigenCount_le_of_dominant {0, 1}
      (fun i hi => by fin_cases i <;> simp_all [cycle5, mmppp]) (by
        intro i hi
        refine sum_abs_cosine_le_one_of_unique _ i _ fun j hj k hk hjk hcj => ?_
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cycle5])
    have hcard : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
    omega

theorem pentagon₁_signature : pentagon₁.toReflectionSystem.signature = (3, 2, 0) := by
  set S := pentagon₁.toReflectionSystem
  have hb : 2 ≤ S.posEigenCount ∧ S.posEigenCount ≤ 3 := cycle5_mmppp_pos_bounds _ _ _ _ _ _ _ _ _ _
  have hdet : 0 < S.B.det := by rw [toReflectionSystem_B, pentagon₁_det]; norm_num
  have hev := S.even_negEigenCount_of_det_pos hdet
  have hz := S.zeroEigenCount_eq_zero_of_det_ne_zero hdet.ne'
  have hsum := S.signature_sum
  obtain ⟨k, hk⟩ := hev
  exact sig_of_counts5 _ (by norm_num) hz (by omega)

theorem pentagon₂_signature : pentagon₂.toReflectionSystem.signature = (2, 3, 0) := by
  set S := pentagon₂.toReflectionSystem
  have hb : 2 ≤ S.posEigenCount ∧ S.posEigenCount ≤ 3 := cycle5_mmppp_pos_bounds _ _ _ _ _ _ _ _ _ _
  have hdet : S.B.det < 0 := by rw [toReflectionSystem_B, pentagon₂_det]; norm_num
  have hodd := S.odd_negEigenCount_of_det_neg hdet
  have hz := S.zeroEigenCount_eq_zero_of_det_ne_zero hdet.ne
  have hsum := S.signature_sum
  obtain ⟨k, hk⟩ := hodd
  exact sig_of_counts5 _ (by norm_num) hz (by omega)

/-- **The drawn pentagon is not rigid**: `(−, −, +, +, +)` has signature `(3, 2, 0)` at
cosines all `1/10` and `(2, 3, 0)` at `(1/10, 1/10, 9/10, 9/10, 1/10)`, both nondegenerate.
Its plus block has three nodes, so same-sign dominance fails, as it must. -/
theorem cycle5_mmppp_not_rigid :
    pentagon₁.sign = pentagon₂.sign ∧
      pentagon₁.toBilinearForm.det ≠ 0 ∧ pentagon₂.toBilinearForm.det ≠ 0 ∧
      pentagon₁.toReflectionSystem.signature = (3, 2, 0) ∧
      pentagon₂.toReflectionSystem.signature = (2, 3, 0) :=
  ⟨rfl, by rw [pentagon₁_det]; norm_num, by rw [pentagon₂_det]; norm_num,
    pentagon₁_signature, pentagon₂_signature⟩

/-- Separated minuses `(−, +, −, +, +)`: every cyclic run has length at most `2`, so the
pentagon is same-sign dominant and its signature is `(3, 2, 0)` wherever `det B ≠ 0`. -/
theorem cycle5_mpmpp_signature (a b c d e : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1) (he : -1 ≤ e ∧ e ≤ 1)
    (hdet : (cycle5 mpmpp a b c d e ha hb hc hd he).toBilinearForm.det ≠ 0) :
    (cycle5 mpmpp a b c d e ha hb hc hd he).toReflectionSystem.signature = (3, 2, 0) := by
  have hdom : (cycle5 mpmpp a b c d e ha hb hc hd he).SameSignDominant :=
    sameSignDominant_of_matching _ (by
      intro i j k hji hki hjk hj hk hcj
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cycle5, mpmpp])
  rw [((cycle5 mpmpp a b c d e ha hb hc hd he).signature_of_sameSignDominant hdom).2.2 hdet]
  rfl

end Cycle5

/-! ### Adding one node: the Schur complement -/

section NodeAddition

/-- **Node addition.** Bordering a nondegenerate form `B` by a new node with diagonal entry
`2δ` and column `u = -2c` multiplies the determinant by the Schur complement
`s = 2δ - uᵀ B⁻¹ u`, the new pivot. -/
theorem nodeAddition_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) [Invertible B]
    (u : Fin n → ℝ) (δ : ℝ) :
    (Matrix.fromBlocks B (Matrix.replicateCol Unit u) (Matrix.replicateRow Unit u)
      (Matrix.of fun _ _ => 2 * δ)).det = B.det * (2 * δ - u ⬝ᵥ (B⁻¹ *ᵥ u)) := by
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_unique (n := Unit), Matrix.invOf_eq_nonsing_inv]
  congr 1
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateRow,
    Matrix.replicateCol, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end NodeAddition

end CosineCoxeterGraph

end MixedSignCoxeter
