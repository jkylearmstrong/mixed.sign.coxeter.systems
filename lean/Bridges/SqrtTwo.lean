/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!
# The square root of two, by hand

The baseline example of `website/lean-side-by-side.qmd`: a Lean proof that follows the textbook
argument line by line. Mathlib already has the theorem as `irrational_sqrt_two`; this version is
for reading, not for use.
-/

/-- No fraction `a / b` in lowest terms equals `√2`. -/
theorem sqrt_two_irrational_manual :
    ¬ ∃ a b : ℕ, b ≠ 0 ∧ Nat.Coprime a b ∧ (a : ℝ) / b = Real.sqrt 2 := by
  rintro ⟨a, b, hb, h_coprime, h_eq⟩
  have h_sq_real : ((a : ℝ) / b) ^ 2 = (Real.sqrt 2) ^ 2 := by rw [h_eq]
  rw [div_pow, Real.sq_sqrt (by norm_num)] at h_sq_real
  have hb_real : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have h_eq_real : (a : ℝ) ^ 2 = 2 * (b : ℝ) ^ 2 := by
    field_simp at h_sq_real
    linarith
  have h_eq_nat : a ^ 2 = 2 * b ^ 2 := by exact_mod_cast h_eq_real
  have h_two_dvd_a_sq : 2 ∣ a ^ 2 := ⟨b ^ 2, h_eq_nat⟩
  have h_two_dvd_a : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h_two_dvd_a_sq
  rcases h_two_dvd_a with ⟨k, rfl⟩
  have h_b_sq : b ^ 2 = 2 * k ^ 2 := by
    linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
  have h_two_dvd_b_sq : 2 ∣ b ^ 2 := ⟨k ^ 2, h_b_sq⟩
  have h_two_dvd_b : 2 ∣ b := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h_two_dvd_b_sq
  have h_dvd_gcd : 2 ∣ Nat.gcd (2 * k) b := Nat.dvd_gcd ⟨k, rfl⟩ h_two_dvd_b
  rw [h_coprime] at h_dvd_gcd
  contradiction
