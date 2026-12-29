/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bridges.Penner
public import ValdiviaPenner.ColumnSums
public import ValdiviaPenner.Compute
public import ValdiviaPenner.PerronFrobenius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Spectral radii and the asymptotic statements

* `specRadius` is Mathlib's spectral radius of a real matrix over `ℂ`, as a real number.
  `specRadius_eq_spectralRadius` proves that it is the dissertation's
  `ReflectionSystem.spectralRadius`, so the two libraries speak about the same number.
* `lemma_2_2` is Lemma 2.2. The bound itself is imported from `Bridges.Penner`.
* `log_specRadius_transition_le` is the bound `log λ(φ_m) ≤ P / m` of p. 9.
* `theorem_3_1_of_lower_bound` and `theorem_1_5_of_bounds` are the deductions of Theorems 3.1 and
  1.5 from Theorem 1.2 (Penner's lower bound). Theorem 1.2 is a *hypothesis*: Mathlib has no
  mapping class groups, so `δ` is an arbitrary function here and nothing ties it to surfaces.
-/

open Matrix MixedSignCoxeter

namespace ValdiviaPenner

/-! ### The spectral radius -/

section SpecRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral radius of a real matrix: Mathlib's `spectralRadius` over `ℂ`, as a real number. -/
noncomputable def specRadius (M : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ (M.map ((↑) : ℝ → ℂ))).toReal

/-- The dissertation's eigenvalue predicate `HasEigenC` is membership in Mathlib's spectrum. -/
theorem mem_spectrum_iff_hasEigenC (M : Matrix ι ι ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map ((↑) : ℝ → ℂ)) ↔ HasEigenC M μ := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using h), hv⟩)

theorem specRadius_nonneg (M : Matrix ι ι ℝ) : 0 ≤ specRadius M := ENNReal.toReal_nonneg

theorem spectralRadius_le_ofReal (M : Matrix ι ι ℝ) {P : ℝ}
    (h : ∀ μ, HasEigenC M μ → ‖μ‖ ≤ P) :
    spectralRadius ℂ (M.map ((↑) : ℝ → ℂ)) ≤ ENNReal.ofReal P := by
  refine iSup₂_le fun μ hμ => ?_
  rw [quasispectrum_eq_spectrum_union_zero] at hμ
  rcases hμ with hμ | rfl
  swap
  · simp
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h μ ((mem_spectrum_iff_hasEigenC M μ).mp hμ))

theorem specRadius_le (M : Matrix ι ι ℝ) {P : ℝ} (hP : 0 ≤ P)
    (h : ∀ μ, HasEigenC M μ → ‖μ‖ ≤ P) : specRadius M ≤ P :=
  ENNReal.toReal_le_of_le_ofReal hP (spectralRadius_le_ofReal M h)

theorem spectralRadius_ne_top (M : Matrix ι ι ℝ) :
    spectralRadius ℂ (M.map ((↑) : ℝ → ℂ)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (spectralRadius_le_ofReal M fun _ hν =>
    Penner.norm_le_of_absColSum_le M hν (P := ∑ j, ∑ i, |M i j|) fun j =>
      Finset.single_le_sum (f := fun j => ∑ i, |M i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))

theorem norm_le_specRadius (M : Matrix ι ι ℝ) {μ : ℂ} (hμ : HasEigenC M μ) :
    ‖μ‖ ≤ specRadius M := by
  have h : ‖μ‖ₑ ≤ spectralRadius ℂ (M.map ((↑) : ℝ → ℂ)) :=
    le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ (M.map ((↑) : ℝ → ℂ))) => ‖k‖ₑ) μ
      (spectrum_subset_quasispectrum ℂ _ ((mem_spectrum_iff_hasEigenC M μ).mpr hμ))
  simpa [specRadius] using ENNReal.toReal_mono (spectralRadius_ne_top M) h

/-- **A join with the dissertation's library**: its `ReflectionSystem.spectralRadius` is Mathlib's
spectral radius over `ℂ`. -/
theorem specRadius_eq_spectralRadius {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) :
    specRadius M = ReflectionSystem.spectralRadius M :=
  le_antisymm
    (specRadius_le M (ReflectionSystem.spectralRadius_nonneg _) fun _ hμ =>
      ReflectionSystem.norm_le_spectralRadius M hμ)
    (ReflectionSystem.spectralRadius_le_of_forall M (specRadius_nonneg M) fun _ hμ =>
      norm_le_specRadius M hμ)

/-- The largest-column-sum bound for every nonnegative matrix. -/
theorem specRadius_le_of_colSum_le (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ∀ j, ∑ i, M i j ≤ P) : specRadius M ≤ P :=
  specRadius_le M hP0 fun _ hμ => Penner.norm_le_of_absColSum_le M hμ fun j => by
    simpa only [abs_of_nonneg (hM _ _)] using hP j

/-- **Lemma 2.2.** The spectral radius of a Perron-Frobenius matrix is at most its largest column
sum. The proof uses only that the entries are nonnegative. -/
theorem lemma_2_2 [Nonempty ι] (M : Matrix ι ι ℝ) (hM : M.IsPrimitive) :
    ∃ j, (∀ j', ∑ i, M i j' ≤ ∑ i, M i j) ∧ specRadius M ≤ ∑ i, M i j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ∑ i, M i j)
    Finset.univ_nonempty
  exact ⟨j, fun j' => hj j' (Finset.mem_univ _), specRadius_le_of_colSum_le M hM.nonneg
    (Finset.sum_nonneg fun _ _ => hM.nonneg _ _) fun j' => hj j' (Finset.mem_univ _)⟩

/-- If every column sum of `M ^ m` is at most `P`, then `log ρ(M) ≤ log P / m`. -/
theorem log_specRadius_le (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) {m : ℕ} (hm : 0 < m) {P : ℝ}
    (hP1 : 1 ≤ P) (hP : ∀ j, ∑ i, (M ^ m) i j ≤ P) :
    Real.log (specRadius M) ≤ Real.log P / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp : specRadius M ≤ Real.exp (Real.log P / m) := by
    refine specRadius_le M (Real.exp_pos _).le fun μ hμ => ?_
    have hpow : ‖μ‖ ^ m ≤ P := by
      rw [← norm_pow]
      refine Penner.norm_le_of_absColSum_le (M ^ m) (Penner.hasEigenC_pow hμ m) fun j => ?_
      simpa only [abs_of_nonneg (pow_entries_nonneg hM m _ _)] using hP j
    rcases (norm_nonneg μ).eq_or_lt with h0 | h0
    · rw [← h0]
      exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp h0, le_div_iff₀ hm']
      have := Real.log_le_log (pow_pos h0 m) hpow
      rw [Real.log_pow] at this
      linarith
  rcases (specRadius_nonneg M).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact div_nonneg (Real.log_nonneg hP1) hm'.le
  · exact (Real.log_le_iff_le_exp h0).mpr hexp

/-- Row sums of powers: if every row sum of `A` is at least `r ≥ 0`, those of `A ^ k` are at least
`r ^ k`. -/
theorem pow_le_rowSum_pow {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, r ≤ ∑ j, A i j) (k : ℕ) (i : ι) : r ^ k ≤ ∑ j, (A ^ k) i j := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    have hexp : ∑ j, (A ^ (k + 1)) i j = ∑ l, A i l * ∑ j, (A ^ k) l j := by
      simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    calc r ^ (k + 1) = r * r ^ k := pow_succ' r k
      _ ≤ (∑ l, A i l) * r ^ k := mul_le_mul_of_nonneg_right (h i) (pow_nonneg hr k)
      _ = ∑ l, A i l * r ^ k := Finset.sum_mul _ _ _
      _ ≤ ∑ l, A i l * ∑ j, (A ^ k) l j :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ih l) (hA i l)
      _ = _ := hexp.symm

open scoped Matrix.Norms.Operator in
/-- The smallest row sum bounds the spectral radius from below: if every row sum of `M ^ m` is at
least `r`, then `r ≤ ρ(M) ^ m`. The proof uses Gelfand's formula, not Perron-Frobenius. -/
theorem le_specRadius_pow [Nonempty ι] (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) {m : ℕ}
    (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, r ≤ ∑ j, (M ^ m) i j) : r ≤ specRadius M ^ m := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  set a : Matrix ι ι ℂ := M.map ((↑) : ℝ → ℂ) with ha
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnorm : ∀ k : ℕ, r ^ k ≤ ‖a ^ (m * k)‖ := by
    intro k
    have hmap : a ^ (m * k) = (M ^ (m * k)).map ((↑) : ℝ → ℂ) :=
      (map_pow (Complex.ofRealHom.mapMatrix) M (m * k)).symm
    have h1 := pow_le_rowSum_pow (pow_entries_nonneg hM m) hr h k i
    rw [← pow_mul] at h1
    refine h1.trans ?_
    have h2 : (∑ j, ‖(a ^ (m * k)) i j‖₊) ≤ ‖a ^ (m * k)‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i => ∑ j, ‖(a ^ (m * k)) i j‖₊) (Finset.mem_univ i)
    have h3 : (∑ j, ‖(a ^ (m * k)) i j‖) ≤ ‖a ^ (m * k)‖ := by
      simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr h2
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) h3
    rw [hmap, Matrix.map_apply, Complex.norm_real]
    exact le_abs_self _
  have hlim : Filter.Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / n : ℝ)) Filter.atTop
      (nhds (specRadius M)) := by
    have h0 := (ENNReal.tendsto_toReal (spectralRadius_ne_top M)).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a)
    refine h0.congr fun n => ?_
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  have hsub : Filter.Tendsto (fun k : ℕ => m * (k + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hm))
      Filter.tendsto_id
  have hle : r ^ (1 / m : ℝ) ≤ specRadius M := by
    refine ge_of_tendsto' (hlim.comp hsub) fun k => ?_
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hroot : r ^ (1 / m : ℝ) = (r ^ (k + 1)) ^ (1 / ((m * (k + 1) : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast r (k + 1), ← Real.rpow_mul hr]
      congr 1
      rw [Nat.cast_mul]
      field_simp
    rw [hroot]
    exact Real.rpow_le_rpow (pow_nonneg hr _) (hnorm (k + 1)) (by positivity)
  calc r = (r ^ (1 / m : ℝ)) ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr, one_div_mul_cancel hm', Real.rpow_one]
    _ ≤ specRadius M ^ m := pow_le_pow_left₀ (Real.rpow_nonneg hr _) hle m

end SpecRadius

/-! ### Theorem 3.1 -/

section Sequence

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

/-- **The upper bound in the proof of Theorem 3.1** (p. 9): the spectral radius of the transition
matrix of `φ_m` satisfies `log λ ≤ log P / m` with one constant `P` for all `m ≥ 2`. No hypothesis
that the curves fill is needed for this half. -/
theorem log_specRadius_transition_le (P : PennerData C D) (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    Real.log (specRadius (P.transition m)) ≤ Real.log P.bound / m :=
  log_specRadius_le _ P.transition_nonneg (by omega) P.one_le_bound
    (colSum_transition_pow_le P hm)

/-- Penner's lower bound is at least `log 2 / (6 |χ|)`. -/
theorem log_two_div_le {g n : ℕ} (h : 2 < 2 * g + n) (h03 : ¬ (g = 0 ∧ n = 3)) :
    Real.log 2 / 6 / (2 * g - 2 + n) ≤ Real.log 2 / (12 * g - 12 + 4 * n) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : (0 : ℝ) < 12 * g - 12 + 4 * n := by
    have : 12 < 12 * g + 4 * n := by omega
    have : (12 : ℝ) < 12 * g + 4 * n := by exact_mod_cast this
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_div]
  exact div_le_div_of_nonneg_left hlog h1 (by linarith)

/-- **Theorem 3.1, given Theorem 1.2.** Let `F_m` have genus `g m` and `n m` punctures, with
`|χ(F_m)| = c m`. If Penner's lower bound holds for the spectral radius of the transition matrix
of `φ_m`, then `log λ(φ_m) ≍ 1 / |χ(F_m)|`. -/
theorem theorem_3_1_of_lower_bound (P : PennerData C D) (g n : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hχ : ∀ m, 2 ≤ m → 2 * g m + n m = c * m + 2)
    (hlow : ∀ m [NeZero m], 2 ≤ m →
      Real.log 2 / (12 * g m - 12 + 4 * n m) ≤ Real.log (specRadius (P.transition m))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ m [NeZero m], 2 ≤ m →
      a / (2 * g m - 2 + n m) ≤ Real.log (specRadius (P.transition m)) ∧
      Real.log (specRadius (P.transition m)) ≤ b / (2 * g m - 2 + n m) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hB := Real.log_nonneg P.one_le_bound
  refine ⟨Real.log 2 / 6, (Real.log P.bound + 1) * c, by positivity, by positivity, ?_⟩
  intro m _ hm
  have hcm : 2 ≤ c * m := hm.trans (Nat.le_mul_of_pos_left m hc)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hχ' : (2 * g m - 2 + n m : ℝ) = c * m := by
    have : (2 * g m + n m : ℝ) = c * m + 2 := by exact_mod_cast hχ m hm
    linarith
  constructor
  · exact (log_two_div_le (by have := hχ m hm; omega) (by have := hχ m hm; omega)).trans
      (hlow m hm)
  · refine (log_specRadius_transition_le P m hm).trans ?_
    rw [hχ', mul_comm (c : ℝ) m, mul_div_mul_right _ _ hc'.ne']
    exact div_le_div_of_nonneg_right (by linarith) hm0.le

/-- The entries of the transition matrix, and of its powers, are natural numbers. -/
theorem exists_nat_transition_pow (P : PennerData C D) (m : ℕ) [NeZero m] (k : ℕ) :
    ∃ N : Matrix (ZMod m × Curve C D) (ZMod m × Curve C D) ℕ,
      P.transition m ^ k = N.map ((↑) : ℕ → ℝ) :=
  ⟨P.transitionNat m ^ k, by
    rw [P.transition_eq_map]
    exact (map_pow (Nat.castRingHom ℝ).mapMatrix (P.transitionNat m) k).symm⟩

/-- Every row sum of `M_{φ_m} ^ m` is at least `2`: each curve meets another one. -/
theorem two_le_rowSum {P : PennerData C D} (h : P.Fills) (m : ℕ) [NeZero m]
    (y : ZMod m × Curve C D) : 2 ≤ ∑ x, (P.transition m ^ m) y x := by
  obtain ⟨N, hN⟩ := exists_nat_transition_pow P m m
  obtain ⟨d, hd⟩ := h.g₁_pos
  have hnontriv : Nontrivial (ZMod m × Curve C D) :=
    ⟨(0, gam), (0, .inl (.inr d)), by simp⟩
  obtain ⟨x, hx⟩ := (h.graph_connected (m := m)).preconnected.exists_adj_of_nontrivial y
  have hpos : ∀ z, 0 < (P.transition m ^ m) y z → 1 ≤ (P.transition m ^ m) y z := by
    intro z hz
    rw [hN, Matrix.map_apply] at hz ⊢
    exact_mod_cast hz
  have h1 := hpos y (transition_pow_m_pos P h.mem_word (Or.inl rfl))
  have h2 := hpos x (transition_pow_m_pos P h.mem_word
    (Or.inr (by rw [P.inter_comm]; exact hx.2)))
  have h3 := Finset.add_le_sum (f := fun z => (P.transition m ^ m) y z) (s := Finset.univ)
    (fun z _ => pow_entries_nonneg P.transition_nonneg m y z) (Finset.mem_univ y)
    (Finset.mem_univ x) hx.1
  linarith

/-- **The lower bound of Theorem 3.1 without Penner's theorem**: `log 2 / m ≤ log λ`, from the
row sums of the transition matrix. -/
theorem log_two_div_le_log_specRadius {P : PennerData C D} (h : P.Fills) (m : ℕ) [NeZero m] :
    Real.log 2 / m ≤ Real.log (specRadius (P.transition m)) := by
  have hm : 0 < m := NeZero.pos m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : Nonempty (ZMod m × Curve C D) := ⟨(0, gam)⟩
  have h2 := le_specRadius_pow (P.transition m) P.transition_nonneg hm (by norm_num)
    (two_le_rowSum h m)
  have := Real.log_le_log (by norm_num) h2
  rw [Real.log_pow] at this
  rw [div_le_iff₀ hm']
  linarith

/-- **Theorem 3.1 for the transition matrices, with no assumption beyond Definition 3.2**: if
`|χ(F_m)| = c m`, then `log λ(M_{φ_m}) ≍ 1 / |χ(F_m)|` for `m ≥ 2`. What remains outside Lean is
that the dilatation of `φ_m` is this spectral radius. -/
theorem theorem_3_1 {P : PennerData C D} (h : P.Fills) (c : ℕ) (hc : 0 < c) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ m [NeZero m], 2 ≤ m →
      a / (c * m) ≤ Real.log (specRadius (P.transition m)) ∧
      Real.log (specRadius (P.transition m)) ≤ b / (c * m) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hB := Real.log_nonneg P.one_le_bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c * Real.log 2, c * (Real.log P.bound + 1), by positivity, by positivity, ?_⟩
  intro m _ hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [mul_div_mul_left _ _ hc'.ne', mul_div_mul_left _ _ hc'.ne']
  exact ⟨log_two_div_le_log_specRadius h m, (log_specRadius_transition_le P m hm).trans
    (div_le_div_of_nonneg_right (by linarith) hm0.le)⟩

end Sequence

/-! ### Theorems 1.2, 1.3 and 1.5 as statements about a function `δ g n` -/

/-- `(g, n)` with negative Euler characteristic, without the thrice-punctured sphere, which has no
pseudo-Anosov mapping class and where the denominator of Theorem 1.2 is `0`. -/
def Admissible (g n : ℕ) : Prop := 2 < 2 * g + n ∧ ¬ (g = 0 ∧ n = 3)

/-- **Theorem 1.2** (Penner) for a function `δ`. Stated, not proved. -/
def Theorem12 (δ : ℕ → ℕ → ℝ) : Prop :=
  ∀ g n, Admissible g n → Real.log 2 / (12 * g - 12 + 4 * n) ≤ Real.log (δ g n)

/-- **Theorem 1.3** (Penner) for a function `δ`: `log δ_{g,0} ≍ 1/g`. Stated, not proved. -/
def Theorem13 (δ : ℕ → ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ g : ℕ, 2 ≤ g → a / g ≤ Real.log (δ g 0) ∧ Real.log (δ g 0) ≤ b / g

/-- **Theorem 1.5** for a function `δ`: on the ray `g = r n`, `log δ_{g,n} ≍ 1/|χ(S_{g,n})|`. The
constants may depend on `r`. -/
def Theorem15 (δ : ℕ → ℕ → ℝ) : Prop :=
  ∀ r : ℚ, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ g n : ℕ, (g : ℚ) = r * n → Admissible g n →
    a / (2 * g - 2 + n) ≤ Real.log (δ g n) ∧ Real.log (δ g n) ≤ b / (2 * g - 2 + n)

/-- What Section 4 takes from Penner sequences: on the ray through `(p, q)`, the surface with
`(g, n) = (m p, m q)` has `log δ ≤ B / m` for `m ≥ 2`. -/
def RayUpperBound (δ : ℕ → ℕ → ℝ) : Prop :=
  ∀ p q : ℕ, 0 < q → p.Coprime q → ∃ B : ℝ, ∀ m : ℕ, 2 ≤ m → Admissible (m * p) (m * q) →
    Real.log (δ (m * p) (m * q)) ≤ B / m

/-- **Theorem 1.5, given Theorem 1.2 and the examples of Section 4.** -/
theorem theorem_1_5_of_bounds {δ : ℕ → ℕ → ℝ} (h12 : Theorem12 δ) (hup : RayUpperBound δ) :
    Theorem15 δ := by
  intro r
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hr : r < 0
  · refine ⟨1, 1, one_pos, one_pos, fun g n hgn hadm => ?_⟩
    exfalso
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hg : (0 : ℚ) ≤ g := Nat.cast_nonneg g
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp only [Nat.cast_zero, mul_zero, Nat.cast_eq_zero] at hgn
      subst hgn
      exact absurd hadm.1 (by omega)
    · have : (0 : ℚ) < n := by exact_mod_cast hn0
      nlinarith
  · have hr0 : 0 ≤ r := not_lt.mp hr
    have hq : 0 < r.den := r.den_pos
    have hnum : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr0)
    obtain ⟨B, hB⟩ := hup r.num.natAbs r.den hq r.reduced
    set p := r.num.natAbs with hp
    set q := r.den with hq'
    set K : ℝ := |B| + |Real.log (δ p q)| + 1 with hK
    have hKpos : 0 < K := by positivity
    have hpq : (0 : ℝ) < 2 * p + q := by
      have : (0 : ℝ) < q := by exact_mod_cast hq
      positivity
    refine ⟨Real.log 2 / 6, K * (2 * p + q), by positivity, by positivity, fun g n hgn hadm => ?_⟩
    refine ⟨(log_two_div_le hadm.1 hadm.2).trans (h12 g n hadm), ?_⟩
    have hcross : g * q = p * n := by
      have hrq : r * q = p := by
        have h1 : r * r.den = r.num := Rat.mul_den_eq_num r
        rw [← hq'] at h1
        rw [h1, ← hnum]
        norm_cast
      have : (g : ℚ) * q = p * n := by rw [hgn, ← hrq]; ring
      exact_mod_cast this
    obtain ⟨m, rfl⟩ : q ∣ n :=
      (Nat.Coprime.symm r.reduced).dvd_of_dvd_mul_left ⟨g, by rw [← hcross]; ring⟩
    obtain rfl : g = m * p := Nat.eq_of_mul_eq_mul_right hq (by rw [hcross]; ring)
    rw [mul_comm q m] at hadm ⊢
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd hadm.1 (by simp)
      · exact h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hstep : Real.log (δ (m * p) (m * q)) ≤ K / m := by
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · obtain rfl : m = 1 := by omega
        have := le_abs_self (Real.log (δ p q))
        have := abs_nonneg B
        simp only [one_mul, Nat.cast_one, div_one]
        linarith
      · refine (hB m h2 hadm).trans (div_le_div_of_nonneg_right ?_ hm'.le)
        have := le_abs_self B
        have := abs_nonneg (Real.log (δ p q))
        linarith
    refine hstep.trans ?_
    have hχ : (0 : ℝ) < 2 * ((m * p : ℕ) : ℝ) - 2 + ((m * q : ℕ) : ℝ) := by
      have : (2 : ℝ) < 2 * ((m * p : ℕ) : ℝ) + ((m * q : ℕ) : ℝ) := by exact_mod_cast hadm.1
      linarith
    rw [div_le_div_iff₀ hm' hχ]
    push_cast at hχ ⊢
    nlinarith

end ValdiviaPenner
