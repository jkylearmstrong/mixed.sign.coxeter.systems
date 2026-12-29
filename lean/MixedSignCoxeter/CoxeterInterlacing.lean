/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Normed
public import MixedSignCoxeter.CoxeterElementSpectrum
public import MixedSignCoxeter.FidelityResults
public import MixedSignCoxeter.FiniteReduction
public import MixedSignCoxeter.RootPositivity

@[expose] public section

/-!
# Theorem 3.28 for the spectral radius, on every classical graph

`CoxeterElementSpectrum.lean` compares the real eigenvalues `> 1` of the Coxeter elements of a
graph and of an induced subgraph. Here we prove that the spectral radius is one of these
eigenvalues, so the comparison holds for the spectral radius itself, with odd cycles allowed.
Everything here needs a classical graph (all nodes positive). With mixed signs the comparison
fails: see Example 3.29 (`example_3_29_minRadius`), where `A₃(+,+,-)` has a smaller spectral
radius than its subgraph `A₂(+,-)`.

## Method

Let the graph be connected and its form `B` indefinite.

* There is `u > 0` with `B u < 0` in every coordinate. By root positivity (Proposition 3.10),
  `g u ≥ u` for every `g ∈ W`, and every vector `y` satisfies `|g y| ≤ c (g u)`, with `c`
  independent of `g`. So the powers of a Coxeter element `w` grow no faster than the positive
  sequence `wᵏ u`.
* Let `ρ` be the spectral radius. If `ρ` is not an eigenvalue, the sums `∑ wᵏ u / xᵏ` stay bounded
  as `x` decreases to `ρ`. Their terms are positive, so the sum converges at `x = ρ`. An eigenvector
  for an eigenvalue of modulus `ρ` keeps the terms away from `0`, which is a contradiction.
* For strictness, let `x₀` be the largest real eigenvalue of `w(Γ)`. The pencil at `x₀` has a
  vector `z > 0` with nonnegative image. If the pencil of a proper subgraph were singular at `x₀`,
  a kernel vector `y`, extended by `0`, would satisfy `|y| = t z` on a set of nodes closed under
  adjacency, so on all of `Γ`.

## Main results

* `spectralRadius_isEigenvalue`: the spectral radius of a Coxeter element of an indefinite
  classical graph is a real eigenvalue greater than `1`.
* `theorem_3_28_spectralRadius`: `λ(w') ≤ λ(w)` for an induced subgraph with the same node order.
* `theorem_3_28_spectralRadius_lt_iff`: for a nonempty proper subgraph of a connected graph, the
  inequality is strict exactly when `Γ` is indefinite.
* `theorem_3_28_deleteNode`: the printed form of Theorem 3.28, for the deletion of one node.
* `theorem_3_28_deleteNode_of_isAcyclic`: if `Γ/(r)` has no cycles, no condition on the order of
  `w₂` is needed.
-/

open Matrix ReflectionSystem Filter Topology

namespace MixedSignCoxeter

variable {n : ℕ} {S : ReflectionSystem n}

/-! ### Coxeter forms -/

lemma coxeterForm_off_nonpos (hC : RootPositivity.IsCoxeterForm S) (i j : Fin n) (hij : i ≠ j) :
    S.B i j ≤ 0 := by
  rcases hC.2 i j hij with ⟨m, hm, h⟩ | h
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hp := Real.pi_pos
    have : 0 ≤ Real.cos (Real.pi / m) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have : 0 ≤ Real.pi / m := by positivity
          linarith)
      (div_le_div_of_nonneg_left hp.le (by norm_num) hm')
    rw [h]; linarith
  · linarith

lemma isCoxeterForm_restrict (hC : RootPositivity.IsCoxeterForm S) {m : ℕ} {f : Fin m → Fin n}
    (hf : Function.Injective f) : RootPositivity.IsCoxeterForm (S.restrict f) :=
  ⟨fun i => hC.1 (f i), fun _ _ hij => hC.2 _ _ (hf.ne hij)⟩

lemma pencil_restrict {m : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) (x : ℝ) :
    pencil (S.restrict f) x = (pencil S x).submatrix f f := by
  ext i j
  simp [pencil, howlettU_apply, restrict, hf.lt_iff_lt, hf.injective.eq_iff]

lemma pencil_off_ne_zero (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) {x : ℝ} (hx : 0 < x) {i j : Fin n}
    (hij : i ≠ j) (h : S.B i j ≠ 0) : pencil S x i j ≠ 0 := by
  have hneg : S.B i j < 0 := lt_of_le_of_ne (hoff i j hij) h
  have hs : S.B j i = S.B i j := S.B_symm.apply i j
  refine ne_of_lt ?_
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · simp only [pencil, Matrix.add_apply, Matrix.smul_apply, transpose_apply, howlettU_apply, hlt,
      hij, hij.symm, hlt.not_gt, ite_true, ite_false, smul_eq_mul, add_zero]
    exact mul_neg_of_pos_of_neg hx hneg
  · simp only [pencil, Matrix.add_apply, Matrix.smul_apply, transpose_apply, howlettU_apply, hlt,
      hij, hij.symm, hlt.not_gt, ite_true, ite_false, smul_eq_mul, mul_zero, zero_add, hs]
    exact hneg

/-- In a connected graph, a nonempty set of nodes closed under adjacency is everything. -/
lemma IsConnected.forall_of_closed (hc : S.IsConnected) {p : Fin n → Prop} {i : Fin n} (hi : p i)
    (hp : ∀ i j, p i → S.B i j ≠ 0 → p j) (j : Fin n) : p j := by
  induction hc i j with
  | refl => exact hi
  | tail _ hbc ih => exact hp _ _ ih hbc

/-! ### A vector `u > 0` with `B u < 0` -/

lemma exists_support_subsolution (hdiag : ∀ i, S.B i i = 2)
    (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) (hB : ¬ S.B.PosSemidef) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, (S.B *ᵥ v) i ≤ 0) ∧
      ∀ i, 0 < v i → (S.B *ᵥ v) i < 0 := by
  obtain ⟨θ, hθ, u, hu, hBu⟩ := exists_eigen_neg_of_not_posSemidef S.B
    (isHermitian_of_transpose_eq S.B_symm) hB
  have hsub : ∀ i, (S.B *ᵥ fun j => |u j|) i ≤ θ * |u i| := by
    intro i
    have h := congrFun hBu i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag] at h ⊢
    have h1 : ∑ j ∈ Finset.univ.erase i, S.B i j * |u j| =
        -∑ j ∈ Finset.univ.erase i, |S.B i j * u j| := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [abs_mul, abs_of_nonpos (hoff i j (Finset.ne_of_mem_erase hj).symm)]
      ring
    have h2 := Finset.abs_sum_le_sum_abs (fun j => S.B i j * u j) (Finset.univ.erase i)
    have h3 : ∑ j ∈ Finset.univ.erase i, S.B i j * u j = (θ - 2) * u i := by linarith
    rw [h3, abs_mul, abs_of_neg (by linarith : θ - 2 < 0)] at h2
    rw [h1]
    linarith
  refine ⟨fun j => |u j|, fun h => hu ?_, fun i => abs_nonneg _, fun i => ?_, fun i hi => ?_⟩
  · ext i; simpa using congrFun h i
  · exact (hsub i).trans (mul_nonpos_of_nonpos_of_nonneg hθ.le (abs_nonneg _))
  · exact (hsub i).trans_lt (mul_neg_of_neg_of_pos hθ hi)

/-- For a connected graph with indefinite form there is `u > 0` with `B u < 0`. -/
theorem exists_pos_mulVec_neg (hdiag : ∀ i, S.B i i = 2) (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0)
    (hB : ¬ S.B.PosSemidef) (hc : S.IsConnected) :
    ∃ u : Fin n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, (S.B *ᵥ u) i < 0 := by
  -- enlarge the support of `v` one node at a time
  have key : ∀ k : ℕ, ∀ v : Fin n → ℝ, (Finset.univ.filter fun i => v i = 0).card = k → v ≠ 0 →
      (∀ i, 0 ≤ v i) → (∀ i, (S.B *ᵥ v) i ≤ 0) → (∀ i, 0 < v i → (S.B *ᵥ v) i < 0) →
      ∃ u : Fin n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, (S.B *ᵥ u) i < 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hk hv h0 h1 h2
      by_cases hall : ∀ i, 0 < v i
      · exact ⟨v, hall, fun i => h2 i (hall i)⟩
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
      have ha' : 0 < v a := lt_of_le_of_ne (h0 a) (Ne.symm ha)
      -- a node `i` with `v i = 0` next to a node `j` with `v j > 0`
      obtain ⟨j, i, hj, hij, hi⟩ : ∃ j i, 0 < v j ∧ S.B j i ≠ 0 ∧ ¬ 0 < v i := by
        by_contra hcon
        push Not at hcon
        exact hall (IsConnected.forall_of_closed hc (p := fun i => 0 < v i) ha' hcon)
      have hvi : v i = 0 := le_antisymm (not_lt.mp hi) (h0 i)
      have hne : i ≠ j := by rintro rfl; exact hi hj
      have hBi : (S.B *ᵥ v) i < 0 := by
        simp only [mulVec, dotProduct]
        refine Finset.sum_neg' (fun l _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · by_cases hl : i = l
          · subst hl; simp [hvi]
          · exact mul_nonpos_of_nonpos_of_nonneg (hoff i l hl) (h0 l)
        · refine mul_neg_of_neg_of_pos (lt_of_le_of_ne (hoff i j hne) ?_) hj
          rwa [S.B_symm.apply]
      set ε := -(S.B *ᵥ v) i / 4 with hε
      have hε0 : 0 < ε := by rw [hε]; linarith
      have hval : ∀ l, (S.B *ᵥ (v + ε • Pi.single i 1)) l = (S.B *ᵥ v) l + ε * S.B l i := by
        intro l
        simp [mulVec_add, mulVec_smul]
      have hB' : ∀ l, l ≠ i → (S.B *ᵥ (v + ε • Pi.single i 1)) l ≤ (S.B *ᵥ v) l := by
        intro l hl
        rw [hval]
        nlinarith [hoff l i hl]
      have hBi' : (S.B *ᵥ (v + ε • Pi.single i 1)) i < 0 := by
        rw [hval, hdiag]; linarith
      have hvl : ∀ l, l ≠ i → (v + ε • Pi.single i 1 : Fin n → ℝ) l = v l := by
        intro l hl; simp [hl]
      have hvi' : (v + ε • Pi.single i 1 : Fin n → ℝ) i = ε := by simp [hvi]
      refine ih _ ?_ (v + ε • Pi.single i 1) rfl ?_ ?_ ?_ ?_
      · rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i, by simp [hvi], ?_⟩)
        · intro l hl
          rw [Finset.mem_filter] at hl ⊢
          by_cases h : l = i
          · subst h; exact ⟨Finset.mem_univ _, hvi⟩
          · rw [hvl l h] at hl; exact hl
        · rw [Finset.mem_filter, hvi']
          exact fun h => hε0.ne' h.2
      · intro h
        have := congrFun h i
        rw [hvi'] at this
        exact hε0.ne' this
      · intro l
        by_cases h : l = i
        · subst h; rw [hvi']; exact hε0.le
        · rw [hvl l h]; exact h0 l
      · intro l
        by_cases h : l = i
        · subst h; exact hBi'.le
        · exact (hB' l h).trans (h1 l)
      · intro l hl
        by_cases h : l = i
        · subst h; exact hBi'
        · rw [hvl l h] at hl
          exact (hB' l h).trans_lt (h2 l hl)
  obtain ⟨v, hv, h0, h1, h2⟩ := exists_support_subsolution hdiag hoff hB
  exact key _ v rfl hv h0 h1 h2

/-! ### Orbits of `u` -/

open RootPositivity in
/-- If `B v ≤ 0` then `g v ≥ v` for every `g ∈ W`. -/
theorem le_wordProd_mulVec (hC : IsCoxeterForm S) {v : Fin n → ℝ}
    (hv : ∀ i, (S.B *ᵥ v) i ≤ 0) (w : List (Fin n)) (r : Fin n) :
    v r ≤ (S.wordProd w *ᵥ v) r := by
  have key : ∀ N : ℕ, ∀ w : List (Fin n), len S (S.wordProd w) = N →
      ∀ r, v r ≤ (S.wordProd w *ᵥ v) r := by
    intro N
    induction N with
    | zero =>
      intro w hw r
      rw [wp_eq_one_of_len_eq_zero S w hw, one_mulVec]
    | succ N ih =>
      intro w hw r
      obtain ⟨y, hy, hyw⟩ := exists_word_len S w
      rw [hw] at hy
      obtain ⟨t, i, rfl⟩ : ∃ t i, y = t ++ [i] := by
        rcases List.eq_nil_or_concat y with rfl | ⟨t, i, h⟩
        · simp at hy
        · exact ⟨t, i, by simpa using h⟩
      have ht : t.length = N := by simpa using hy
      have h1 : len S (S.wordProd t) = N := by
        have ha := len_le S t
        have hb := len_append_singleton S t i
        rw [hyw, hw] at hb
        omega
      have h2 := nonneg_of_len_lt hC N t h1 i (by rw [hyw, hw, h1]; omega) r
      have h3 := ih t h1 r
      rw [← hyw, wp_append, wp_singleton, ← mulVec_mulVec, refl_mulVec, hC.1, mulVec_sub,
        mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have := mul_nonneg (neg_nonneg.mpr (hv i)) h2
      linarith
  exact key _ w rfl r

/-- Every vector is dominated by `u`, uniformly over the group. -/
theorem exists_abs_wordProd_le (hC : RootPositivity.IsCoxeterForm S) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < u i) (hBu : ∀ i, (S.B *ᵥ u) i < 0) (y : Fin n → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w r, |(S.wordProd w *ᵥ y) r| ≤ c * (S.wordProd w *ᵥ u) r := by
  set c : ℝ := ∑ i, (|(S.B *ᵥ y) i| / -(S.B *ᵥ u) i + |y i| / u i) with hc
  have hterm : ∀ i, 0 ≤ |(S.B *ᵥ y) i| / -(S.B *ᵥ u) i ∧ 0 ≤ |y i| / u i := fun i =>
    ⟨div_nonneg (abs_nonneg _) (by linarith [hBu i]), div_nonneg (abs_nonneg _) (hu i).le⟩
  have hle : ∀ i, |(S.B *ᵥ y) i| / -(S.B *ᵥ u) i + |y i| / u i ≤ c := fun i =>
    Finset.single_le_sum (f := fun i => |(S.B *ᵥ y) i| / -(S.B *ᵥ u) i + |y i| / u i)
      (fun i _ => add_nonneg (hterm i).1 (hterm i).2) (Finset.mem_univ i)
  have h1 : ∀ i, |(S.B *ᵥ y) i| ≤ c * -(S.B *ᵥ u) i := fun i =>
    (div_le_iff₀ (by linarith [hBu i])).mp (by linarith [hle i, (hterm i).2])
  have h2 : ∀ i, |y i| ≤ c * u i := fun i =>
    (div_le_iff₀ (hu i)).mp (by linarith [hle i, (hterm i).1])
  refine ⟨c, Finset.sum_nonneg fun i _ => add_nonneg (hterm i).1 (hterm i).2, fun w r => ?_⟩
  have ha := le_wordProd_mulVec hC (v := c • u - y) (fun i => by
    simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [h1 i, neg_abs_le ((S.B *ᵥ y) i)]) w r
  have hb := le_wordProd_mulVec hC (v := c • u + y) (fun i => by
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [h1 i, le_abs_self ((S.B *ᵥ y) i)]) w r
  simp only [mulVec_sub, mulVec_add, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at ha hb
  have := abs_le.mp (h2 r)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Powers of a real matrix and its complex eigenvalues -/

lemma mem_spectrum_iff_hasEigenC (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) :
    lam ∈ spectrum ℂ (M.map (↑) : Matrix (Fin n) (Fin n) ℂ) ↔ HasEigenC M lam := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]

section Gelfand

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Some eigenvalue `λ` has the largest modulus, and `Mᵏ / xᵏ → 0` for every `x > |λ|`. -/
theorem exists_dominant_eigenvalue [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ lam : ℂ, HasEigenC M lam ∧ (∀ mu, HasEigenC M mu → ‖mu‖ ≤ ‖lam‖) ∧
      ∀ x : ℝ, ‖lam‖ < x → ∀ y : Fin n → ℝ,
        Tendsto (fun k : ℕ => (x ^ k)⁻¹ • (M ^ k *ᵥ y)) atTop (𝓝 0) := by
  set A : Matrix (Fin n) (Fin n) ℂ := M.map (↑) with hA
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.completeSpace ℂ _
  obtain ⟨lam, hlam, hrad⟩ := spectrum.exists_eNorm_eq_spectralRadius A
  refine ⟨lam, (mem_spectrum_iff_hasEigenC M lam).mp hlam, fun mu hmu => ?_, fun x hx y => ?_⟩
  · have h := (mem_spectrum_iff_hasEigenC M mu).mpr hmu
    have h1 : ‖mu‖ₑ ≤ _root_.spectralRadius ℂ A := le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ quasispectrum ℂ A) => ‖k‖ₑ) mu
        (spectrum_subset_quasispectrum ℂ A h)
    rw [← hrad] at h1
    exact eNorm_le_iff_norm_le.mp h1
  · obtain ⟨t, ht1, ht2⟩ := exists_between hx
    have ht0 : 0 < t := (norm_nonneg _).trans_lt ht1
    have hx0 : 0 < x := ht0.trans ht2
    have hlt : _root_.spectralRadius ℂ A < ENNReal.ofReal t := by
      rw [← hrad, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr ht1
    have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually
      (gt_mem_nhds hlt)
    have hbound : ∀ᶠ k : ℕ in atTop, ‖(x ^ k)⁻¹ • A ^ k‖ ≤ (t / x) ^ k := by
      filter_upwards [hev, eventually_gt_atTop 0] with k hk hk0
      have h1 : ‖A ^ k‖ ^ (1 / k : ℝ) < t := (ENNReal.ofReal_lt_ofReal_iff ht0).mp hk
      have h2 : ‖A ^ k‖ ≤ t ^ k := by
        have := pow_le_pow_left₀ (by positivity) h1.le k
        rwa [← Real.rpow_natCast (‖A ^ k‖ ^ (1 / k : ℝ)), ← Real.rpow_mul (norm_nonneg _),
          one_div_mul_cancel (by exact_mod_cast hk0.ne'), Real.rpow_one] at this
      calc ‖(x ^ k)⁻¹ • A ^ k‖ ≤ (x ^ k)⁻¹ * ‖A ^ k‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ (x ^ k)⁻¹ * t ^ k := by gcongr
        _ = (t / x) ^ k := by rw [div_pow]; ring
    have hzero : Tendsto (fun k : ℕ => (x ^ k)⁻¹ • A ^ k) atTop (𝓝 0) :=
      squeeze_zero_norm' hbound (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hx0).mpr ht2))
    have hentry : ∀ i j, Tendsto (fun k : ℕ => (x ^ k)⁻¹ * (M ^ k) i j) atTop (𝓝 0) := by
      intro i j
      have h1 : Continuous fun Z : Matrix (Fin n) (Fin n) ℂ => (Z i j).re :=
        Complex.continuous_re.comp (continuous_id.matrix_elem i j)
      have h2 := (h1.tendsto 0).comp hzero
      simp only [Matrix.zero_apply, Complex.zero_re] at h2
      have hpow : ∀ k, A ^ k = (M ^ k).map (↑) := fun k =>
        (map_pow (Complex.ofRealHom.mapMatrix) M k).symm
      refine h2.congr fun k => ?_
      simp only [Function.comp, hpow, Matrix.smul_apply, map_apply, Complex.real_smul]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [tendsto_pi_nhds]
    intro i
    have h := tendsto_finsetSum Finset.univ fun j _ => (hentry i j).mul_const (y j)
    simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc] using h

end Gelfand

/-! ### The spectral radius is an eigenvalue -/

/-- `(M^k *ᵥ y)` for a Coxeter element is a word acting on `y`. -/
lemma principalElement_pow_eq_wordProd (S : ReflectionSystem n) (k : ℕ) :
    ∃ w : List (Fin n), S.principalElement ^ k = S.wordProd w := by
  induction k with
  | zero => exact ⟨[], by simp [wordProd]⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w ++ (List.finRange n).map (1 : Equiv.Perm (Fin n)), ?_⟩
    rw [RootPositivity.wp_append, ← hw, pow_succ, principalElement_eq_ofPerm_one]
    rfl

lemma howlettU_mul_sub (x : ℝ) :
    howlettU S.B * (x • 1 - S.principalElement) = pencil S x := by
  rw [Matrix.mul_sub, howlett_U_mul_principalElement, pencil, Matrix.mul_smul, Matrix.mul_one,
    sub_neg_eq_add]

/-- **The spectral radius is an eigenvalue**, for a connected graph with indefinite form. -/
theorem dominant_eigenvalue_of_isConnected (hC : RootPositivity.IsCoxeterForm S)
    (hB : ¬ S.B.PosSemidef) (hc : S.IsConnected) :
    ∃ rho : ℝ, HasEigenC S.principalElement rho ∧
      ∀ mu, HasEigenC S.principalElement mu → ‖mu‖ ≤ rho := by
  have hoff := coxeterForm_off_nonpos hC
  have hn : NeZero n := ⟨by
    rintro rfl
    exact hB ⟨isHermitian_of_transpose_eq S.B_symm, fun v => by simp [Subsingleton.elim v 0]⟩⟩
  obtain ⟨u, hu, hBu⟩ := exists_pos_mulVec_neg hC.1 hoff hB hc
  obtain ⟨x₀, hx₀, -, hdet₀⟩ := exists_threshold hC.1 hoff hB
  set M := S.principalElement with hM
  obtain ⟨lam, hlam, hmax, hdecay⟩ := exists_dominant_eigenvalue M
  set rho := ‖lam‖ with hrho
  refine ⟨rho, ?_, hmax⟩
  have hrho0 : 0 < rho := by
    have := hmax _ ((hasEigenC_real_iff x₀).mpr hdet₀)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith
  by_contra hno
  have hdet : (pencil S rho).det ≠ 0 := fun h => hno ((hasEigenC_real_iff rho).mpr h)
  have hpos : ∀ k r, 0 < (M ^ k *ᵥ u) r := by
    intro k r
    obtain ⟨w, hw⟩ := principalElement_pow_eq_wordProd S k
    rw [hM, hw]
    exact (hu r).trans_le (le_wordProd_mulVec hC (fun i => (hBu i).le) w r)
  -- an eigenvector for `λ` gives `δ ρ^k ≤ (M^k u) r`
  obtain ⟨r, δ, hδ, hlow⟩ : ∃ r, ∃ δ > 0, ∀ k, δ * rho ^ k ≤ (M ^ k *ᵥ u) r := by
    obtain ⟨v, hv, heig⟩ := hlam
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hv
    obtain ⟨c₁, hc₁, h₁⟩ := exists_abs_wordProd_le hC hu hBu fun i => (v i).re
    obtain ⟨c₂, hc₂, h₂⟩ := exists_abs_wordProd_le hC hu hBu fun i => (v i).im
    have hvr : 0 < ‖v r‖ := norm_pos_iff.mpr hr
    refine ⟨r, ‖v r‖ / (c₁ + c₂ + 1), by positivity, fun k => ?_⟩
    obtain ⟨w, hw⟩ := principalElement_pow_eq_wordProd S k
    have hpow : ((M ^ k).map (↑) : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = lam ^ k • v := by
      have h : ((M ^ k).map (↑) : Matrix (Fin n) (Fin n) ℂ) = (M.map (↑)) ^ k :=
        map_pow (Complex.ofRealHom.mapMatrix) M k
      rw [h, pow_mulVec_of_mulVec_eq_smul heig]
    have hr' := congrFun hpow r
    have hre : (lam ^ k * v r).re = (M ^ k *ᵥ fun i => (v i).re) r := by
      rw [← smul_eq_mul, ← Pi.smul_apply, ← hr']
      simp [mulVec, dotProduct]
    have him : (lam ^ k * v r).im = (M ^ k *ᵥ fun i => (v i).im) r := by
      rw [← smul_eq_mul, ← Pi.smul_apply, ← hr']
      simp [mulVec, dotProduct]
    have h3 := Complex.norm_le_abs_re_add_abs_im (lam ^ k * v r)
    rw [hre, him, norm_mul, norm_pow] at h3
    have h4 := h₁ w r
    have h5 := h₂ w r
    rw [← hw, ← hM] at h4 h5
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hpos k r]
  -- the partial sums are bounded by the resolvent
  let g : ℝ → Fin n → ℝ := fun x =>
    (pencil S x).det⁻¹ • ((pencil S x).adjugate *ᵥ (x • (howlettU S.B *ᵥ u)))
  let s : ℕ → ℝ → Fin n → ℝ := fun N x => ∑ k ∈ Finset.range N, (x ^ k)⁻¹ • (M ^ k *ᵥ u)
  have hsolve : ∀ x, (pencil S x).det ≠ 0 → ∀ y : Fin n → ℝ,
      (pencil S x).det⁻¹ • ((pencil S x).adjugate *ᵥ (pencil S x *ᵥ y)) = y := by
    intro x hx y
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ hx,
      one_smul]
  have hs : ∀ x, x ≠ 0 → ∀ N, pencil S x *ᵥ s N x =
      x • (howlettU S.B *ᵥ u) - x • (howlettU S.B *ᵥ ((x ^ N)⁻¹ • (M ^ N *ᵥ u))) := by
    intro x hx N
    induction N with
    | zero => simp [s]
    | succ N ih =>
      have h1 : s (N + 1) x = s N x + (x ^ N)⁻¹ • (M ^ N *ᵥ u) := Finset.sum_range_succ _ _
      have h2 : pencil S x *ᵥ ((x ^ N)⁻¹ • (M ^ N *ᵥ u)) =
          x • (howlettU S.B *ᵥ ((x ^ N)⁻¹ • (M ^ N *ᵥ u))) -
            x • (howlettU S.B *ᵥ ((x ^ (N + 1))⁻¹ • (M ^ (N + 1) *ᵥ u))) := by
        rw [← howlettU_mul_sub, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← hM,
          mulVec_smul M, mulVec_mulVec u M, ← pow_succ', mulVec_sub, mulVec_smul _ x]
        congr 1
        rw [mulVec_smul, mulVec_smul, smul_smul]
        congr 1
        rw [pow_succ]
        field_simp
      rw [h1, mulVec_add, ih, h2]
      abel
  have hbound : ∀ x, rho < x → ∀ N, s N x r ≤ g x r := by
    intro x hx N
    have hx0 : 0 < x := hrho0.trans hx
    have hdx : (pencil S x).det ≠ 0 := fun h => by
      have := hmax _ ((hasEigenC_real_iff x).mpr h)
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le] at this
      linarith
    have hmono : Monotone fun N => s N x r := by
      refine monotone_nat_of_le_succ fun N => ?_
      have h1 : s (N + 1) x = s N x + (x ^ N)⁻¹ • (M ^ N *ᵥ u) := Finset.sum_range_succ _ _
      simp only [h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := mul_pos (inv_pos.mpr (pow_pos hx0 N)) (hpos N r)
      linarith
    have hlim : Tendsto (fun N => s N x) atTop (𝓝 (g x)) := by
      have hcont : Continuous fun y : Fin n → ℝ => (pencil S x).det⁻¹ •
          ((pencil S x).adjugate *ᵥ (x • (howlettU S.B *ᵥ u) - x • (howlettU S.B *ᵥ y))) := by
        fun_prop
      have h := (hcont.tendsto 0).comp (hdecay x hx u)
      simp only [mulVec_zero, smul_zero, sub_zero] at h
      refine h.congr fun N => ?_
      simp only [Function.comp]
      rw [← hs x hx0.ne' N, hsolve x hdx]
    exact hmono.ge_of_tendsto ((continuous_apply r).continuousAt.tendsto.comp hlim) N
  have hgc : ContinuousAt (fun x => g x r) rho := by
    have h1 : ContinuousAt g rho :=
      (continuous_pencil.matrix_det.continuousAt.inv₀ hdet).smul
        (continuous_pencil.matrix_adjugate.matrix_mulVec
          (continuous_id.smul continuous_const)).continuousAt
    exact (continuous_apply r).continuousAt.comp h1
  have hsc : ∀ N, ContinuousAt (fun x => s N x r) rho := by
    intro N
    simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine tendsto_finsetSum _ fun k _ => ?_
    exact ((continuousAt_id.pow k).inv₀ (pow_ne_zero k hrho0.ne')).mul continuousAt_const
  have hrhob : ∀ N, s N rho r ≤ g rho r := fun N =>
    le_of_tendsto_of_tendsto ((hsc N).tendsto.mono_left nhdsWithin_le_nhds)
      (hgc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi rho)))
      (eventually_of_mem self_mem_nhdsWithin fun x hx => hbound x hx N)
  have hgrow : ∀ N : ℕ, N * δ ≤ s N rho r := by
    intro N
    simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← nsmul_eq_mul, ← Finset.card_range N, ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hrho0 k)]
    exact hlow k
  obtain ⟨N, hN⟩ := exists_nat_gt (g rho r / δ)
  rw [div_lt_iff₀ hδ] at hN
  linarith [hgrow N, hrhob N]

/-- An eigenvalue of modulus `> 1` is bounded in modulus by a real eigenvalue. The graph need not
be connected. -/
theorem exists_real_eigenvalue_ge (hC : RootPositivity.IsCoxeterForm S) {lam : ℂ}
    (h1 : 1 < ‖lam‖) (h : HasEigenC S.principalElement lam) :
    ∃ x : ℝ, ‖lam‖ ≤ x ∧ HasEigenC S.principalElement x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hc : S.IsConnected
  · have hB : ¬ S.B.PosSemidef := fun hp => by
      rw [norm_eq_one_of_posSemidef hp h] at h1
      exact lt_irrefl _ h1
    obtain ⟨rho, hr, hmax⟩ := dominant_eigenvalue_of_isConnected hC hB hc
    exact ⟨rho, hmax _ h, hr⟩
  -- otherwise split off a set `p` of nodes with no edge to its complement
  obtain ⟨p, ⟨a, ha⟩, ⟨b, hb⟩, hp⟩ : ∃ p : Fin n → Prop, (∃ a, p a) ∧ (∃ b, ¬ p b) ∧
      ∀ i j, p i → ¬ p j → S.B i j = 0 := by
    simp only [ReflectionSystem.IsConnected, not_forall] at hc
    obtain ⟨a, b, hab⟩ := hc
    refine ⟨fun i => Relation.ReflTransGen (fun u v => S.B u v ≠ 0) a i, ⟨a, .refl⟩, ⟨b, hab⟩,
      fun i j hi hj => ?_⟩
    by_contra hij
    exact hj (hi.tail hij)
  -- an eigenvector that is nonzero on `q` restricts to `q`
  have key : ∀ q : Fin n → Prop, (∃ b, ¬ q b) → (∀ i j, q i → ¬ q j → S.B i j = 0) →
      (∃ v : Fin n → ℂ, (∃ i, q i ∧ v i ≠ 0) ∧ lam • ((howlettU S.B).map (↑) *ᵥ v) +
        ((howlettU S.B).map (↑) : Matrix _ _ ℂ)ᵀ *ᵥ v = 0) →
      ∃ x : ℝ, ‖lam‖ ≤ x ∧ HasEigenC S.principalElement x := by
    classical
    rintro q ⟨b, hb⟩ hq ⟨v, ⟨i, hi, hvi⟩, hv⟩
    set s : Finset (Fin n) := Finset.univ.filter q with hs
    have hmem : ∀ j, j ∈ s ↔ q j := fun j => by simp [hs]
    set f := s.orderEmbOfFin rfl with hf
    have hfq : ∀ k, q (f k) := fun k => (hmem _).mp (s.orderEmbOfFin_mem rfl k)
    have hcard : s.card < n := by
      have := Finset.card_lt_univ_of_notMem (s := s) (x := b) (by rw [hmem]; exact hb)
      simpa using this
    have hsum : ∀ F : Fin n → ℂ, (∀ j, ¬ q j → F j = 0) → ∑ k, F (f k) = ∑ j, F j := by
      intro F hF
      have himg : Finset.univ.image f = s := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
      rw [← Finset.sum_image (s := Finset.univ) (g := f) (f := F)
        (fun a _ b _ h => f.injective h), himg]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
        hF j (fun h => hj ((hmem j).mpr h))
    have hU : ∀ k l, howlettU (S.restrict f).B k l = howlettU S.B (f k) (f l) := by
      intro k l
      simp [howlettU_apply, restrict, f.injective.eq_iff]
    have hU0 : ∀ k j, ¬ q j → howlettU S.B (f k) j = 0 ∧ howlettU S.B j (f k) = 0 := by
      intro k j hj
      have h1 := hq _ _ (hfq k) hj
      have h2 : S.B j (f k) = 0 := by rw [S.B_symm.apply]; exact h1
      have hne : f k ≠ j := fun h => hj (h ▸ hfq k)
      simp [howlettU_apply, h1, h2, hne, hne.symm]
    have hsub : HasEigenC (S.restrict f).principalElement lam := by
      rw [hasEigenC_principalElement_iff]
      refine ⟨v ∘ f, fun h0 => ?_, ?_⟩
      · obtain ⟨k, hk⟩ : ∃ k, f k = i := by
          rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe, hmem]
          exact hi
        exact hvi (by simpa [hk] using congrFun h0 k)
      · ext k
        have hk := congrFun hv (f k)
        simp only [Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, map_apply, transpose_apply,
          Pi.zero_apply, Function.comp, hU] at hk ⊢
        rw [hsum (fun j => (howlettU S.B (f k) j : ℂ) * v j)
            (fun j hj => by rw [(hU0 k j hj).1]; simp),
          hsum (fun j => (howlettU S.B j (f k) : ℂ) * v j)
            (fun j hj => by rw [(hU0 k j hj).2]; simp)]
        exact hk
    obtain ⟨x, hx, hxe⟩ := ih _ hcard (isCoxeterForm_restrict hC f.injective) hsub
    obtain ⟨y, hy, hye⟩ := theorem_3_28_general hC.1 (coxeterForm_off_nonpos hC) f.strictMono
      (h1.trans_le hx) hxe
    exact ⟨y, hx.trans hy, hye⟩
  obtain ⟨v, hv, hv0⟩ := (hasEigenC_principalElement_iff lam).mp h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  by_cases hpi : p i
  · exact key p ⟨b, hb⟩ hp ⟨v, ⟨i, hpi, hi⟩, hv0⟩
  · refine key (fun j => ¬ p j) ⟨a, not_not.mpr ha⟩ (fun j k hj hk => ?_) ⟨v, ⟨i, hpi, hi⟩, hv0⟩
    rw [S.B_symm.apply]
    exact hp _ _ (not_not.mp hk) hj

/-! ### Strictness -/

/-- For a connected graph, the pencil at the threshold is positive in the weak sense. -/
lemma exists_pos_pencil_nonneg (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) (hc : S.IsConnected)
    (hn : 0 < n) {x₀ : ℝ} (hx₀ : 1 < x₀)
    (habove : ∀ x, x₀ < x → IsPositivePencil (pencil S x)) :
    ∃ z : Fin n → ℝ, (∀ i, 0 < z i) ∧ ∀ i, 0 ≤ (pencil S x₀ *ᵥ z) i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- normalise the positive vectors, and take a limit by compactness
  let simplex : Set (Fin n → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1}
  have hsimplex : IsCompact simplex := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ fun z hz => ?_
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · exact ⟨hz.1, fun i =>
        (Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)).trans hz.2.le⟩
  let K : Set (ℝ × (Fin n → ℝ)) := {q | q ∈ Set.Icc x₀ (x₀ + 1) ×ˢ simplex ∧
    ∀ i, 0 ≤ (pencil S q.1 *ᵥ q.2) i}
  have hK : IsCompact K := by
    have hcl : IsClosed {q : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ (pencil S q.1 *ᵥ q.2) i} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_le continuous_const ?_
      exact (continuous_apply i).comp
        ((continuous_pencil.comp continuous_fst).matrix_mulVec continuous_snd)
    exact (isCompact_Icc.prod hsimplex).inter_right hcl
  have himg : IsClosed (Prod.fst '' K) := (hK.image continuous_fst).isClosed
  have hsub : Set.Ioc x₀ (x₀ + 1) ⊆ Prod.fst '' K := by
    rintro x ⟨h1, h2⟩
    obtain ⟨z, hz, hMz⟩ := habove x h1
    have hs : 0 < ∑ i, z i := Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty
    refine ⟨(x, (∑ i, z i)⁻¹ • z), ⟨⟨⟨h1.le, h2⟩, fun i => ?_, ?_⟩, fun i => ?_⟩, rfl⟩
    · exact mul_nonneg (inv_pos.mpr hs).le (hz i).le
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr hs).le (hMz i).le
  have hmem : x₀ ∈ Prod.fst '' K := by
    have h := closure_minimal hsub himg
    rw [closure_Ioc (by linarith)] at h
    exact h ⟨le_rfl, by linarith⟩
  obtain ⟨⟨x₁, z⟩, ⟨⟨-, hz0, hz1⟩, hz⟩, hx₁⟩ := hmem
  replace hx₁ : x₁ = x₀ := hx₁
  rw [hx₁] at hz
  replace hz0 : ∀ i, 0 ≤ z i := hz0
  replace hz1 : ∑ i, z i = 1 := hz1
  refine ⟨z, ?_, hz⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := hcon
  have hall : ∀ j, z j = 0 := by
    refine IsConnected.forall_of_closed hc (p := fun j => z j = 0) (le_antisymm ha (hz0 a))
      fun i j hi hij => ?_
    by_cases hne : i = j
    · exact hne ▸ hi
    have hterm : ∀ l ∈ Finset.univ, pencil S x₀ i l * z l ≤ 0 := by
      intro l _
      by_cases hl : i = l
      · subst hl; simp [hi]
      · exact mul_nonpos_of_nonpos_of_nonneg
          (pencil_off_nonpos hoff (by linarith) i l hl) (hz0 l)
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp
      (le_antisymm (Finset.sum_nonpos hterm) (hz i)) j (Finset.mem_univ j)
    exact (mul_eq_zero.mp h0).resolve_left (pencil_off_ne_zero hoff (by linarith) hne hij)
  simp [hall] at hz1

/-- A proper subgraph of a connected graph has a nonsingular pencil at the threshold of `Γ`. -/
lemma pencil_restrict_det_ne_zero (hoff : ∀ i j, i ≠ j → S.B i j ≤ 0) (hc : S.IsConnected)
    (hdiag : ∀ i, S.B i i = 2) {x : ℝ} (hx : 0 < x) {z : Fin n → ℝ} (hz : ∀ i, 0 < z i)
    (hPz : ∀ i, 0 ≤ (pencil S x *ᵥ z) i) {m : ℕ} {f : Fin m → Fin n} (hf : StrictMono f)
    {b : Fin n} (hb : ∀ k, f k ≠ b) : (pencil (S.restrict f) x).det ≠ 0 := by
  intro h0
  obtain ⟨y, hy, hPy⟩ := exists_mulVec_eq_zero_iff.mpr h0
  rw [pencil_restrict hf] at hPy
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hy
  -- the largest ratio `|y| / z`
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => |y k| / z (f k))
    ⟨k₀, Finset.mem_univ _⟩
  set t := |y k| / z (f k) with ht
  have hle : ∀ l, |y l| ≤ t * z (f l) := fun l =>
    (div_le_iff₀ (hz _)).mp (hk l (Finset.mem_univ l))
  have ht0 : 0 < t := (div_pos (abs_pos.mpr hk₀) (hz _)).trans_le (hk k₀ (Finset.mem_univ _))
  have hoffx := pencil_off_nonpos hoff hx.le
  have hdiagx : ∀ i, pencil S x i i = x + 1 := fun i => by
    simp only [pencil, Matrix.add_apply, Matrix.smul_apply, transpose_apply, howlettU_diag hdiag,
      smul_eq_mul, mul_one]
  -- the nodes where the ratio is attained are closed under adjacency
  have hall := IsConnected.forall_of_closed hc (p := fun i => ∃ k, f k = i ∧ |y k| = t * z i)
    (i := f k) ⟨k, rfl, (div_mul_cancel₀ _ (hz _).ne').symm⟩ ?_ b
  · obtain ⟨l, hl, -⟩ := hall
    exact hb l hl
  rintro _ j ⟨k, rfl, hk⟩ hj
  by_cases hkj : f k = j
  · exact ⟨k, hkj, hkj ▸ hk⟩
  -- `a = |y|`, extended by `0`
  classical
  set a : Fin n → ℝ := fun i => if h : ∃ l, f l = i then |y h.choose| else 0 with ha
  have haf : ∀ l, a (f l) = |y l| := fun l => by
    have h : ∃ l', f l' = f l := ⟨l, rfl⟩
    simp only [ha, dite_eq_left h, hf.injective h.choose_spec]
  have hanot : ∀ i, (¬ ∃ l, f l = i) → a i = 0 := fun i h => by simp only [ha, dite_eq_right h]
  have hale : ∀ i, a i ≤ t * z i := by
    intro i
    by_cases h : ∃ l, f l = i
    · obtain ⟨l, rfl⟩ := h
      rw [haf]; exact hle l
    · rw [hanot i h]; exact (mul_pos ht0 (hz i)).le
  have hPa : (pencil S x *ᵥ a) (f k) ≤ 0 := by
    have hsum : (pencil S x *ᵥ a) (f k) = ∑ l, pencil S x (f k) (f l) * |y l| := by
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun i _ hi => by
          rw [hanot i (by simpa using hi), mul_zero],
        Finset.sum_image fun a _ b _ h => hf.injective h]
      simp only [haf]
    have h1 := congrFun hPy k
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply] at h1
    rw [hsum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiagx] at h1 ⊢
    have h2 : ∑ l ∈ Finset.univ.erase k, pencil S x (f k) (f l) * |y l| =
        -∑ l ∈ Finset.univ.erase k, |pencil S x (f k) (f l) * y l| := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [abs_mul, abs_of_nonpos (hoffx _ _ (hf.injective.ne (Finset.ne_of_mem_erase hl).symm))]
      ring
    have h3 := Finset.abs_sum_le_sum_abs (fun l => pencil S x (f k) (f l) * y l)
      (Finset.univ.erase k)
    rw [show ∑ l ∈ Finset.univ.erase k, pencil S x (f k) (f l) * y l = -((x + 1) * y k) by
      linarith, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < x + 1)] at h3
    linarith
  -- `t z - a ≥ 0` vanishes at `f k`, and its image there is `≥ 0`
  have hterm : ∀ i ∈ Finset.univ, pencil S x (f k) i * (t * z i - a i) ≤ 0 := by
    intro i _
    by_cases hi : f k = i
    · subst hi; rw [haf, hk]; simp
    · exact mul_nonpos_of_nonpos_of_nonneg (hoffx _ _ hi) (by linarith [hale i])
  have hge : 0 ≤ ∑ i, pencil S x (f k) i * (t * z i - a i) := by
    have : ∑ i, pencil S x (f k) i * (t * z i - a i) =
        t * (pencil S x *ᵥ z) (f k) - (pencil S x *ᵥ a) (f k) := by
      simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    linarith [mul_nonneg ht0.le (hPz (f k))]
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp
    (le_antisymm (Finset.sum_nonpos hterm) hge) j (Finset.mem_univ j)
  have h1 := (mul_eq_zero.mp h0).resolve_left (pencil_off_ne_zero hoff hx hkj hj)
  by_cases h : ∃ l, f l = j
  · obtain ⟨l, rfl⟩ := h
    exact ⟨l, rfl, by rw [← haf]; linarith⟩
  · rw [hanot j h] at h1
    linarith [mul_pos ht0 (hz j)]

/-! ### The spectral radius of `s_1 s_2 ⋯ s_n` -/

/-- If `B` is not positive semidefinite, the threshold of the pencil is the spectral radius. -/
theorem spectralRadius_eq_threshold (hC : RootPositivity.IsCoxeterForm S) {x₀ : ℝ} (hx₀ : 1 < x₀)
    (habove : ∀ x, x₀ < x → IsPositivePencil (pencil S x)) (hdet : (pencil S x₀).det = 0) :
    ReflectionSystem.spectralRadius S.principalElement = x₀ := by
  refine le_antisymm (spectralRadius_le_of_forall _ (by linarith) fun mu hmu => ?_) ?_
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, hxe⟩ := exists_real_eigenvalue_ge hC (hx₀.trans hlt) hmu
    have hx' := hlt.trans_le hx
    exact (habove x hx').det_ne_zero
      (pencil_off_nonpos (coxeterForm_off_nonpos hC) (by linarith)) ((hasEigenC_real_iff x).mp hxe)
  · have := norm_le_spectralRadius _ ((hasEigenC_real_iff x₀).mpr hdet)
    rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this

lemma spectralRadius_eq_one_of_posSemidef (hn : 0 < n) (hB : S.B.PosSemidef) :
    ReflectionSystem.spectralRadius S.principalElement = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨lam, hlam, -⟩ := exists_dominant_eigenvalue S.principalElement
  refine le_antisymm (spectralRadius_le_of_forall _ zero_le_one fun mu hmu =>
    (norm_eq_one_of_posSemidef hB hmu).le) ?_
  rw [← norm_eq_one_of_posSemidef hB hlam]
  exact norm_le_spectralRadius _ hlam

lemma one_lt_spectralRadius_iff (hC : RootPositivity.IsCoxeterForm S) :
    1 < ReflectionSystem.spectralRadius S.principalElement ↔ ¬ S.B.PosSemidef := by
  refine ⟨fun h hB => ?_, fun hB => ?_⟩
  · have := spectralRadius_le_of_forall S.principalElement zero_le_one fun mu hmu =>
      (norm_eq_one_of_posSemidef hB hmu).le
    linarith
  · obtain ⟨x₀, h1, h2, h3⟩ := exists_threshold hC.1 (coxeterForm_off_nonpos hC) hB
    rwa [spectralRadius_eq_threshold hC h1 h2 h3]

lemma spectralRadius_restrict_le (hC : RootPositivity.IsCoxeterForm S) {m : ℕ}
    {f : Fin m → Fin n} (hf : StrictMono f) :
    ReflectionSystem.spectralRadius (S.restrict f).principalElement ≤
      ReflectionSystem.spectralRadius S.principalElement := by
  refine spectralRadius_le_of_forall _ (spectralRadius_nonneg _) fun mu hmu => ?_
  have hn : 0 < n := by
    obtain ⟨v, hv, -⟩ := hmu
    obtain ⟨k, -⟩ := Function.ne_iff.mp hv
    exact Fin.pos (f k)
  rcases le_or_gt ‖mu‖ 1 with h | h
  · refine h.trans ?_
    by_cases hB : S.B.PosSemidef
    · exact (spectralRadius_eq_one_of_posSemidef hn hB).ge
    · exact ((one_lt_spectralRadius_iff hC).mpr hB).le
  · obtain ⟨x, hx, hxe⟩ := exists_real_eigenvalue_ge (isCoxeterForm_restrict hC hf.injective) h hmu
    obtain ⟨y, hy, hye⟩ := theorem_3_28_general hC.1 (coxeterForm_off_nonpos hC) hf
      (h.trans_le hx) hxe
    have := norm_le_spectralRadius _ hye
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith

lemma spectralRadius_restrict_lt (hC : RootPositivity.IsCoxeterForm S) (hc : S.IsConnected)
    (hB : ¬ S.B.PosSemidef) {m : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) {b : Fin n}
    (hb : ∀ k, f k ≠ b) :
    ReflectionSystem.spectralRadius (S.restrict f).principalElement <
      ReflectionSystem.spectralRadius S.principalElement := by
  have hoff := coxeterForm_off_nonpos hC
  have hC' := isCoxeterForm_restrict hC hf.injective
  refine lt_of_le_of_ne (spectralRadius_restrict_le hC hf) fun heq => ?_
  obtain ⟨x₀, h1, h2, h3⟩ := exists_threshold hC.1 hoff hB
  obtain ⟨z, hz, hPz⟩ := exists_pos_pencil_nonneg hoff hc (Fin.pos b) h1 h2
  have hS := spectralRadius_eq_threshold hC h1 h2 h3
  have hB' : ¬ (S.restrict f).B.PosSemidef :=
    (one_lt_spectralRadius_iff hC').mp (by rw [heq, hS]; exact h1)
  obtain ⟨x₁, h1', h2', h3'⟩ := exists_threshold hC'.1 (coxeterForm_off_nonpos hC') hB'
  rw [spectralRadius_eq_threshold hC' h1' h2' h3', hS] at heq
  subst heq
  exact pencil_restrict_det_ne_zero hoff hc hC.1 (by linarith) hz hPz hf hb h3'

/-! ### Every order of the generators -/

lemma spectralRadius_submatrix_perm (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    ReflectionSystem.spectralRadius (M.submatrix σ σ) = ReflectionSystem.spectralRadius M := by
  simp only [ReflectionSystem.spectralRadius, hasEigenC_submatrix_perm]

lemma posSemidef_restrict_perm (σ : Equiv.Perm (Fin n)) :
    (S.restrict σ).B.PosSemidef ↔ S.B.PosSemidef :=
  posSemidef_submatrix_equiv σ

lemma isConnected_restrict_perm (hc : S.IsConnected) (σ : Equiv.Perm (Fin n)) :
    (S.restrict σ).IsConnected := by
  intro i j
  have h : ∀ k, Relation.ReflTransGen (fun u v => (S.restrict σ).B u v ≠ 0) i (σ.symm k) := by
    refine IsConnected.forall_of_closed hc (i := σ i) (by simpa using .refl) fun a b ha hab => ?_
    refine ha.tail ?_
    simpa [restrict] using hab
  simpa using h (σ j)

/-- If the word `w'` of the subgraph, read in `Γ`, is a subword of `w`, then after listing the
nodes of both graphs in the order of the words the inclusion is increasing. -/
lemma exists_strictMono_of_sublist {m : ℕ} {f : Fin m → Fin n} {σ : Equiv.Perm (Fin n)}
    {τ : Equiv.Perm (Fin m)}
    (h : (((List.finRange m).map τ).map f).Sublist ((List.finRange n).map σ)) :
    StrictMono (σ.symm ∘ f ∘ τ) := by
  have h1 := h.map σ.symm
  simp only [List.map_map] at h1
  rw [show (σ.symm ∘ σ : Fin n → Fin n) = id by ext; simp, List.map_id] at h1
  have h2 := (List.pairwise_lt_finRange n).sublist h1
  rw [List.pairwise_map] at h2
  intro i j hij
  have h3 := List.pairwise_iff_getElem.mp h2 i j (by simp) (by simp) hij
  simpa using h3

lemma indefinite_iff_not_posSemidef (hC : RootPositivity.IsCoxeterForm S) :
    FormIndefinite S.B ↔ ¬ S.B.PosSemidef := by
  rw [posSemidef_iff_qf]
  refine ⟨fun ⟨_, v, hv⟩ h => (h v).not_gt hv, fun h => ?_⟩
  push Not at h
  obtain ⟨v, hv⟩ := h
  have hne : Nonempty (Fin n) := by
    by_contra he
    rw [not_nonempty_iff] at he
    simp [qf, dotProduct] at hv
  obtain ⟨i⟩ := hne
  exact ⟨⟨Pi.single i 1, by rw [qf_diag_two hC.1]; norm_num⟩, v, hv⟩

/-- **The spectral radius of a Coxeter element is an eigenvalue**: let `Γ` be an indefinite
classical Coxeter graph, bipartite or not, and `w` the product of the generators in any order.
Then the spectral radius of `w` is a real eigenvalue of `w` greater than `1`. -/
theorem spectralRadius_isEigenvalue (Γ : MixedSignCoxeterGraph n) (hΓ : Γ.IsClassical)
    (hind : FormIndefinite Γ.toBilinearForm) {w : List (Fin n)} (hw : IsPrincipalWord w) :
    1 < ReflectionSystem.spectralRadius (Γ.toReflectionSystem.wordProd w) ∧
      HasEigenC (Γ.toReflectionSystem.wordProd w)
        (ReflectionSystem.spectralRadius (Γ.toReflectionSystem.wordProd w) : ℝ) := by
  obtain ⟨σ, rfl⟩ := (definition_2_53_isPrincipalWord_iff w).mp hw
  have hC := RootPositivity.isCoxeterForm_of_isClassical hΓ
  have hB := (indefinite_iff_not_posSemidef hC).mp hind
  set S := Γ.toReflectionSystem
  have hCσ := isCoxeterForm_restrict hC σ.injective
  obtain ⟨x₀, h1, h2, h3⟩ := exists_threshold hCσ.1 (coxeterForm_off_nonpos hCσ)
    ((posSemidef_restrict_perm σ).not.mpr hB)
  have hS := spectralRadius_eq_threshold hCσ h1 h2 h3
  have he := (hasEigenC_real_iff x₀).mpr h3
  rw [principalElement_restrict_perm, spectralRadius_submatrix_perm] at hS
  rw [principalElement_restrict_perm, hasEigenC_submatrix_perm] at he
  change 1 < ReflectionSystem.spectralRadius (principalElementOfPerm S σ) ∧
    HasEigenC (principalElementOfPerm S σ)
      (ReflectionSystem.spectralRadius (principalElementOfPerm S σ) : ℝ)
  rw [hS]
  exact ⟨h1, he⟩

section Interlacing

variable {m : ℕ} (Γ : MixedSignCoxeterGraph n) (hΓ : Γ.IsClassical) {f : Fin m → Fin n}
  {w : List (Fin n)} {w' : List (Fin m)} (hw : IsPrincipalWord w)
  (hw' : IsPrincipalWord w') (hsub : (w'.map f).Sublist w)

include hΓ hw hw' hsub

/-- **Theorem 3.28, corrected, for the spectral radius**: let `Γ` be a classical Coxeter graph,
bipartite or not, and `Γ'` the induced subgraph on the nodes `f 0, f 1, …`. Let `w` and `w'` be
Coxeter elements that multiply the common nodes in the same order. Then `λ(w') ≤ λ(w)`. -/
theorem theorem_3_28_spectralRadius :
    ReflectionSystem.spectralRadius ((Γ.toReflectionSystem.restrict f).wordProd w') ≤
      ReflectionSystem.spectralRadius (Γ.toReflectionSystem.wordProd w) := by
  obtain ⟨σ, rfl⟩ := (definition_2_53_isPrincipalWord_iff w).mp hw
  obtain ⟨τ, rfl⟩ := (definition_2_53_isPrincipalWord_iff w').mp hw'
  have hC := RootPositivity.isCoxeterForm_of_isClassical hΓ
  set S := Γ.toReflectionSystem
  have hg := exists_strictMono_of_sublist hsub
  have h := spectralRadius_restrict_le (isCoxeterForm_restrict hC σ.injective) hg
  have he : (S.restrict σ).restrict (σ.symm ∘ f ∘ τ) = (S.restrict f).restrict τ := by
    simp [restrict, Function.comp_def, submatrix_submatrix]
  rw [he, principalElement_restrict_perm, principalElement_restrict_perm,
    spectralRadius_submatrix_perm, spectralRadius_submatrix_perm] at h
  exact h

/-- **Theorem 3.28, the strict inequality**: let `Γ` be a connected classical graph and `Γ'` a
nonempty proper induced subgraph, with the common nodes multiplied in the same order. Then
`λ(w') < λ(w)` if and only if `Γ` is indefinite. (Otherwise both sides are `1`.) -/
theorem theorem_3_28_spectralRadius_lt_iff (hc : Γ.toReflectionSystem.IsConnected) (hm : 0 < m)
    (hmn : m < n) :
    ReflectionSystem.spectralRadius ((Γ.toReflectionSystem.restrict f).wordProd w') <
      ReflectionSystem.spectralRadius (Γ.toReflectionSystem.wordProd w) ↔
        FormIndefinite Γ.toBilinearForm := by
  obtain ⟨σ, rfl⟩ := (definition_2_53_isPrincipalWord_iff w).mp hw
  obtain ⟨τ, rfl⟩ := (definition_2_53_isPrincipalWord_iff w').mp hw'
  have hC := RootPositivity.isCoxeterForm_of_isClassical hΓ
  refine Iff.trans ?_ (indefinite_iff_not_posSemidef hC).symm
  set S := Γ.toReflectionSystem
  have hg := exists_strictMono_of_sublist hsub
  have he : (S.restrict σ).restrict (σ.symm ∘ f ∘ τ) = (S.restrict f).restrict τ := by
    simp [restrict, Function.comp_def, submatrix_submatrix]
  have h1 : ReflectionSystem.spectralRadius ((S.restrict f).restrict τ).principalElement =
      ReflectionSystem.spectralRadius
        ((S.restrict f).wordProd ((List.finRange m).map τ)) := by
    rw [principalElement_restrict_perm, spectralRadius_submatrix_perm]; rfl
  have h2 : ReflectionSystem.spectralRadius (S.restrict σ).principalElement =
      ReflectionSystem.spectralRadius (S.wordProd ((List.finRange n).map σ)) := by
    rw [principalElement_restrict_perm, spectralRadius_submatrix_perm]; rfl
  rw [← h1, ← h2, ← he]
  refine ⟨fun h hB => ?_, fun hB => ?_⟩
  · have hBσ := (posSemidef_restrict_perm (S := S) σ).mpr hB
    rw [spectralRadius_eq_one_of_posSemidef (hm.trans hmn) hBσ,
      spectralRadius_eq_one_of_posSemidef hm (hBσ.submatrix _)] at h
    exact lt_irrefl _ h
  · obtain ⟨b, hb⟩ : ∃ b, ∀ k, (σ.symm ∘ f ∘ τ) k ≠ b := by
      by_contra hcon
      push Not at hcon
      have := Fintype.card_le_of_surjective _ hcon
      simp at this
      omega
    exact spectralRadius_restrict_lt (isCoxeterForm_restrict hC σ.injective)
      (isConnected_restrict_perm hc σ) ((posSemidef_restrict_perm σ).not.mpr hB) hg hb

end Interlacing

/-- **Theorem 3.28, corrected, in the printed form**: let `Γ` be a classical Coxeter graph and
`w₁` a Coxeter element of `W(Γ)`. Delete the node `r`, and let `w₂` be the Coxeter element of
`W(Γ/(r))` with the order of `w₁`. Then `λ(w₁) ≥ λ(w₂)`, and `λ(w₁) > λ(w₂)` if `Γ` is connected
and indefinite. -/
theorem theorem_3_28_deleteNode (Γ : MixedSignCoxeterGraph (n + 1)) (hΓ : Γ.IsClassical)
    (r : Fin (n + 1)) {w₁ : List (Fin (n + 1))} {w₂ : List (Fin n)} (h₁ : IsPrincipalWord w₁)
    (h₂ : IsPrincipalWord w₂) (hsub : (w₂.map r.succAbove).Sublist w₁) :
    ReflectionSystem.spectralRadius ((Γ.toReflectionSystem.deleteNode r).wordProd w₂) ≤
        ReflectionSystem.spectralRadius (Γ.toReflectionSystem.wordProd w₁) ∧
      (Γ.toReflectionSystem.IsConnected → FormIndefinite Γ.toBilinearForm →
        ReflectionSystem.spectralRadius ((Γ.toReflectionSystem.deleteNode r).wordProd w₂) <
          ReflectionSystem.spectralRadius (Γ.toReflectionSystem.wordProd w₁)) := by
  have hdel : Γ.toReflectionSystem.deleteNode r = Γ.toReflectionSystem.restrict r.succAbove := rfl
  rw [hdel]
  refine ⟨theorem_3_28_spectralRadius Γ hΓ h₁ h₂ hsub, fun hc hind => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- one node: its form is not indefinite
    obtain ⟨-, v, hv⟩ := hind
    have hd := (RootPositivity.isCoxeterForm_of_isClassical hΓ).1 0
    change Γ.toBilinearForm 0 0 = 2 at hd
    have h1 : qf Γ.toBilinearForm v = v 0 * (Γ.toBilinearForm 0 0 * v 0) := by
      simp only [qf, dotProduct, mulVec]
      exact (Fin.sum_univ_one _).trans (congrArg _ (Fin.sum_univ_one _))
    rw [h1, hd] at hv
    nlinarith [mul_self_nonneg (v 0)]
  · exact (theorem_3_28_spectralRadius_lt_iff Γ hΓ h₁ h₂ hsub hc hn (Nat.lt_succ_self n)).mpr hind

/-- Deleting the node `r` from a Coxeter word of `Γ` leaves a Coxeter word of `Γ/(r)`. -/
lemma exists_isPrincipalWord_deleteNode (r : Fin (n + 1)) {w : List (Fin (n + 1))}
    (hw : IsPrincipalWord w) :
    ∃ w' : List (Fin n), IsPrincipalWord w' ∧ (w'.map r.succAbove).Sublist w := by
  obtain ⟨w', hw'⟩ : ∃ w' : List (Fin n), w'.map r.succAbove = w.filter (· ≠ r) := by
    rw [← Set.mem_range, Set.range_list_map]
    intro i hi
    rw [Fin.range_succAbove]
    simpa using (List.mem_filter.mp hi).2
  refine ⟨w', ⟨?_, fun i => ?_⟩, hw' ▸ List.filter_sublist⟩
  · exact List.Nodup.of_map _ (hw' ▸ hw.1.filter _)
  · have h : r.succAbove i ∈ w'.map r.succAbove := by
      rw [hw', List.mem_filter]
      exact ⟨hw.2 _, by simp [Fin.succAbove_ne]⟩
    obtain ⟨j, hj, hji⟩ := List.mem_map.mp h
    exact Fin.succAbove_right_injective hji ▸ hj

/-- **Theorem 3.28 for any two Coxeter elements**, when `Γ/(r)` has no cycles: the order of `w₂`
does not matter then, because all Coxeter elements of a forest are conjugate (Theorem 2.58). -/
theorem theorem_3_28_deleteNode_of_isAcyclic (Γ : MixedSignCoxeterGraph (n + 1))
    (hΓ : Γ.IsClassical) (r : Fin (n + 1))
    (hG : (Γ.toReflectionSystem.deleteNode r).diagram.IsAcyclic) {w₁ : List (Fin (n + 1))}
    {w₂ : List (Fin n)} (h₁ : IsPrincipalWord w₁) (h₂ : IsPrincipalWord w₂) :
    ReflectionSystem.spectralRadius ((Γ.toReflectionSystem.deleteNode r).wordProd w₂) ≤
        ReflectionSystem.spectralRadius (Γ.toReflectionSystem.wordProd w₁) ∧
      (Γ.toReflectionSystem.IsConnected → FormIndefinite Γ.toBilinearForm →
        ReflectionSystem.spectralRadius ((Γ.toReflectionSystem.deleteNode r).wordProd w₂) <
          ReflectionSystem.spectralRadius (Γ.toReflectionSystem.wordProd w₁)) := by
  obtain ⟨w, hw, hsub⟩ := exists_isPrincipalWord_deleteNode r h₁
  rw [spectralRadius_eq_of_conjInW (theorem_2_58_principal_conj_of_isAcyclic _ hG h₂ hw)]
  exact theorem_3_28_deleteNode Γ hΓ r h₁ hw hsub

end MixedSignCoxeter
