/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HironakaCoxeter.Section2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

@[expose] public section

/-!
# Section 3: the statements about polynomials

* `lemma_3_28`: any roots `λ_n > 1` of `x^{2n} - x^{n+1} - x^n - x^{n-1} + 1` satisfy
  `λ_n^n → (3 + √5)/2`. `exists_root` shows that there are such roots.
* `theorem_1_7_of_dilatations`: the accumulation point of Theorem 1.7, from Proposition 3.25,
  Corollary 3.24 and a hypothesis that the classes are closures of Coxeter mapping classes.
-/

open Polynomial Filter Topology

namespace HironakaCoxeter

/-! ### The limit of the dilatations -/

/-- The Lanneau-Thiffeault polynomial `x^{2n} - x^{n+1} - x^n - x^{n-1} + 1` (p. 4) as a function.
The paper's sequence is `n = 3k`. -/
def LT (n : ℕ) (x : ℝ) : ℝ := x ^ (2 * n) - x ^ (n + 1) - x ^ n - x ^ (n - 1) + 1

/-- There is a root larger than `1`. -/
theorem exists_root (n : ℕ) (hn : 2 ≤ n) : ∃ x : ℝ, 1 < x ∧ LT n x = 0 := by
  have hc : ContinuousOn (LT n) (Set.Icc 1 4) := by unfold LT; fun_prop
  have h1 : LT n 1 = -1 := by simp [LT]
  have h4 : 0 ≤ LT n 4 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have e : LT (m + 1) 4 = 16 * (4 ^ m) ^ 2 - 21 * 4 ^ m + 1 := by
      simp only [LT, Nat.add_sub_cancel]; ring
    rw [e]
    have : (4 : ℝ) ≤ 4 ^ m := le_self_pow₀ (by norm_num) (by omega)
    nlinarith
  obtain ⟨x, hx, h0⟩ := intermediate_value_Icc (by norm_num) hc (show (0 : ℝ) ∈ _ from ⟨by rw [h1]; norm_num, h4⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, h0⟩
  rintro rfl
  rw [h1] at h0; norm_num at h0

/-- The equation of a root in terms of `y = x^n`: `x (y² + 1) = y (x² + x + 1)`. -/
lemma LT_root {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : LT n x = 0) :
    x * ((x ^ n) ^ 2 + 1) = x ^ n * (x ^ 2 + x + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [LT, Nat.add_sub_cancel] at h
  linear_combination x * h

/-- `x^n` is the larger solution of `y + 1/y = 1 + x + 1/x`. -/
lemma pow_eq_of_root {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 < x) (h : LT n x = 0) :
    x ^ n = ((1 + x + x⁻¹) + Real.sqrt ((1 + x + x⁻¹) ^ 2 - 4)) / 2 := by
  have hr := LT_root hn h
  have hy : 1 < x ^ n := one_lt_pow₀ hx (by omega)
  set y := x ^ n
  have hS : 1 + x + x⁻¹ = y + y⁻¹ := by
    field_simp
    linear_combination -hr
  have hyi : y * y⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hle : y⁻¹ ≤ y := (inv_le_one_of_one_le₀ hy.le).trans hy.le
  rw [hS, show (y + y⁻¹) ^ 2 - 4 = (y - y⁻¹) ^ 2 by linear_combination 4 * hyi,
    Real.sqrt_sq (by linarith)]
  ring

/-- The roots tend to `1`. -/
lemma root_tendsto_one (lam : ℕ → ℝ) (h1 : ∀ n, 2 ≤ n → 1 < lam n)
    (h0 : ∀ n, 2 ≤ n → LT n (lam n) = 0) : Tendsto lam atTop (𝓝 1) := by
  have hb : ∀ n, 2 ≤ n → lam n ≤ 1 + 2 * ((n - 1 : ℕ) : ℝ)⁻¹ := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hx := h1 _ hn
    have hr := LT_root (by omega) (h0 _ hn)
    set x := lam (m + 1)
    have hy : 1 < x ^ (m + 1) := one_lt_pow₀ hx (by omega)
    have hlt : x ^ m < 3 := by
      by_contra hge
      have h3 : 3 * x ≤ x ^ (m + 1) := by rw [pow_succ]; nlinarith
      nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy), mul_le_mul_of_nonneg_left h3
        (show 0 ≤ x * x ^ (m + 1) by positivity), mul_pos (show 0 < x ^ (m + 1) by positivity)
        (mul_pos (sub_pos.mpr hx) (show 0 < 2 * x + 1 by linarith))]
    have hber := one_add_mul_le_pow (show (-2 : ℝ) ≤ x - 1 by linarith) m
    rw [add_sub_cancel] at hber
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [Nat.add_sub_cancel, ← sub_le_iff_le_add', ← div_eq_mul_inv, le_div_iff₀ hm]
    linarith
  have hlim : Tendsto (fun n : ℕ => 1 + 2 * ((n - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
    simpa using (this.const_mul 2).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn using (h1 n hn).le
  · filter_upwards [eventually_ge_atTop 2] with n hn using hb n hn

/-- **Lemma 3.28** for the polynomials: `λ_n^n → (3 + √5)/2`. The paper's sequence is `n = 3k`. -/
theorem lemma_3_28 (lam : ℕ → ℝ) (h1 : ∀ n, 2 ≤ n → 1 < lam n)
    (h0 : ∀ n, 2 ≤ n → LT n (lam n) = 0) :
    Tendsto (fun n => lam n ^ n) atTop (𝓝 ((3 + Real.sqrt 5) / 2)) := by
  have hl := root_tendsto_one lam h1 h0
  have hS : Tendsto (fun n => 1 + lam n + (lam n)⁻¹) atTop (𝓝 3) := by
    have := (hl.const_add 1).add (hl.inv₀ one_ne_zero)
    norm_num at this
    exact this
  have hT : Tendsto (fun n => ((1 + lam n + (lam n)⁻¹) +
      Real.sqrt ((1 + lam n + (lam n)⁻¹) ^ 2 - 4)) / 2) atTop (𝓝 ((3 + Real.sqrt 5) / 2)) := by
    have := (hS.add ((hS.pow 2).sub_const 4).sqrt).div_const 2
    norm_num at this
    exact this
  refine hT.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (pow_eq_of_root (by omega) (h1 n hn) (h0 n hn)).symm

lemma golden_sq : Real.goldenRatio ^ 2 = (3 + Real.sqrt 5) / 2 := by
  rw [Real.goldenRatio_sq, Real.goldenRatio]; ring

/-- `λ_n^{2n-4}`, the normalized dilatation on a closed surface with `χ = -(2n - 4)`, tends to
the fourth power of the golden ratio. -/
theorem normalized_tendsto (lam : ℕ → ℝ) (h1 : ∀ n, 2 ≤ n → 1 < lam n)
    (h0 : ∀ n, 2 ≤ n → LT n (lam n) = 0) :
    Tendsto (fun n => lam n ^ (2 * n - 4)) atTop (𝓝 (Real.goldenRatio ^ 4)) := by
  have h := ((lemma_3_28 lam h1 h0).pow 2).div ((root_tendsto_one lam h1 h0).pow 4) (by norm_num)
  rw [← golden_sq, one_pow, div_one, ← pow_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hx := h1 n hn
  rw [Pi.div_apply, div_eq_iff (by positivity), ← pow_mul, ← pow_add]
  congr 1; omega

/-- The values stay below their limit, so they accumulate there. -/
lemma normalized_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 < x) (h : LT n x = 0) :
    x ^ (2 * n - 4) < Real.goldenRatio ^ 4 := by
  have hr := LT_root (by omega) h
  have hy : 1 < x ^ n := one_lt_pow₀ hx (by omega)
  have hg1 := Real.goldenRatio_sq
  have hg2 := Real.one_lt_goldenRatio
  set g := Real.goldenRatio
  have hg4 : g ^ 4 = 3 * g ^ 2 - 1 := by linear_combination (g ^ 2 + g - 1) * hg1
  have ha : 2 < g ^ 2 := by linarith
  have key : x ^ n < g ^ 2 * x ^ 2 := by
    by_contra hge
    rw [not_lt] at hge
    -- `t ↦ t + 1/t` increases, so `y ≥ g² x²` would make `y + 1/y` too large
    set y := x ^ n
    have h2 : 1 < g ^ 2 * x ^ 2 := by nlinarith
    have h3 : (g ^ 2 * x ^ 2) * (y ^ 2 + 1) ≥ y * ((g ^ 2 * x ^ 2) ^ 2 + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ (g ^ 2 * x ^ 2) * y - 1 by nlinarith)]
    have h4 : g ^ 2 * x * (x ^ 2 + x + 1) < (g ^ 2 * x ^ 2) ^ 2 + 1 := by
      have e : (g ^ 2 * x ^ 2) ^ 2 + 1 - g ^ 2 * x * (x ^ 2 + x + 1) =
          (x - 1) * (g ^ 2 * (x * (3 * x ^ 2 + 2 * x + 1)) - (x ^ 3 + x ^ 2 + x + 1)) := by
        linear_combination x ^ 4 * hg4
      have : 0 < g ^ 2 * (x * (3 * x ^ 2 + 2 * x + 1)) - (x ^ 3 + x ^ 2 + x + 1) := by
        have hp : 0 < x * (3 * x ^ 2 + 2 * x + 1) := by positivity
        nlinarith [mul_lt_mul_of_pos_right ha hp, pow_pos (show 0 < x by linarith) 3]
      nlinarith [mul_pos (sub_pos.mpr hx) this]
    have h5 : (g ^ 2 * x ^ 2) * (y ^ 2 + 1) = y * (g ^ 2 * x * (x ^ 2 + x + 1)) := by
      linear_combination (g ^ 2 * x) * hr
    nlinarith [mul_lt_mul_of_pos_left h4 (show 0 < y by linarith)]
  have hx4 : 0 < x ^ 4 := by positivity
  have e : x ^ (2 * n - 4) * x ^ 4 = (x ^ n) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have : x ^ (2 * n - 4) * x ^ 4 < g ^ 4 * x ^ 4 := by
    rw [e]; nlinarith [show 0 < x ^ n by linarith]
  exact lt_of_mul_lt_mul_right this hx4.le

/-- **Theorem 1.7** from the paper's Section 3.8. `S` stands for the set of normalized
dilatations of the closures. The hypothesis collects what is not in Lean: for even `k` the class
`φ_k` is orientable with dilatation a root of `LT (3k)` (Proposition 3.25, Corollary 3.26), on a
closed surface of genus `3k - 1` (Corollary 3.24), so `|χ| = 6k - 4`. -/
theorem theorem_1_7_of_dilatations (S : Set ℝ) (lam : ℕ → ℝ) (h1 : ∀ n, 2 ≤ n → 1 < lam n)
    (h0 : ∀ n, 2 ≤ n → LT n (lam n) = 0)
    (hS : ∀ k, 1 ≤ k → Even k → lam (3 * k) ^ (6 * k - 4) ∈ S) :
    AccPt (Real.goldenRatio ^ 4) (𝓟 S) := by
  rw [accPt_iff_frequently]
  have hk : Tendsto (fun j : ℕ => 3 * (2 * (j + 1))) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id]; omega) tendsto_id
  refine ((normalized_tendsto lam h1 h0).comp hk).frequently (Eventually.frequently ?_)
  refine Eventually.of_forall fun j => ?_
  have h2 : 2 ≤ 3 * (2 * (j + 1)) := by omega
  refine ⟨(normalized_lt h2 (h1 _ h2) (h0 _ h2)).ne, ?_⟩
  have := hS (2 * (j + 1)) (by omega) (even_two_mul _)
  rwa [show 6 * (2 * (j + 1)) - 4 = 2 * (3 * (2 * (j + 1))) - 4 by omega] at this

end HironakaCoxeter
