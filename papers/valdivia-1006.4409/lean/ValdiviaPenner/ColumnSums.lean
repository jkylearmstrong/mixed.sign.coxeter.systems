/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ValdiviaPenner.Model
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The column sums of `M_{φ_m} ^ m` do not depend on `m`

This is the step on p. 9 of the paper, "the dilatation of the `m`th iterate is bounded by a
constant". The paper reads it off a printed block matrix for `M ^ m`. Here it is proved from
`PennerData.transition`: the row vector of column sums is followed through `m` steps, and it takes
only the values `sums₁`, `sums₂`, `sums₃`, which are defined without `m`.
-/

open Matrix

namespace ValdiviaPenner

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

/-- One twist of the word acting on the weights `u` of the first piece; `s` is the weight of the
connecting curve of the piece before it. -/
def PennerData.stepTwist (P : PennerData C D) (s : ℝ) (u : Curve C D → ℝ) (w : C ⊕ D) :
    Curve C D → ℝ :=
  Function.update u (.inl w) (u (.inl w) + match w with
    | .inl c => ∑ d, u (.inl (.inr d)) * P.cd c d
    | .inr d => ∑ c, u (.inl (.inl c)) * P.cd c d + (u gam * P.g₁ d + s * P.g₂ d))

/-- `ω` and then `d_γ` on the weights `u` of the first piece; `q` holds the weights of the next. -/
def PennerData.step (P : PennerData C D) (s : ℝ) (u q : Curve C D → ℝ) : Curve C D → ℝ :=
  let v := P.word.foldl (P.stepTwist s) u
  Function.update v gam
    (v gam + ∑ d, (v (.inl (.inr d)) * P.g₁ d + q (.inl (.inr d)) * P.g₂ d))

/-- The word part of a step does not see the next piece, and only the entry at `γ` does. -/
theorem PennerData.step_inl (P : PennerData C D) (s : ℝ) (u q q' : Curve C D → ℝ) (w : C ⊕ D) :
    P.step s u q (.inl w) = P.step s u q' (.inl w) := by
  simp [PennerData.step]

theorem PennerData.step_congr (P : PennerData C D) (s : ℝ) (u : Curve C D → ℝ)
    {q q' : Curve C D → ℝ} (h : ∀ w, q (.inl w) = q' (.inl w)) : P.step s u q = P.step s u q' := by
  simp [PennerData.step, h]

variable {m : ℕ} [NeZero m]

theorem vecMul_twist (P : PennerData C D) (x : ZMod m × Curve C D → ℝ)
    (p z : ZMod m × Curve C D) :
    (x ᵥ* P.twist p) z = x z + if z = p then ∑ y, x y * P.inter p y else 0 := by
  simp only [vecMul, dotProduct, PennerData.twist, mul_add, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  split_ifs <;> simp

theorem vecMul_rot (x : ZMod m × Curve C D → ℝ) (j : ZMod m) (k : Curve C D) :
    (x ᵥ* rot C D m) (j + 1, k) = x (j, k) := by
  simp only [vecMul, dotProduct, rot, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (j, k)]
  · simp
  · rintro ⟨i, l⟩ _ hne
    rw [ite_eq_right]
    rintro h
    simp only [Prod.mk.injEq, add_left_inj] at h
    exact hne (by rw [h.1, h.2])
  · simp

omit [NeZero m] in
theorem zero_eq_add_one_iff (i : ZMod m) : 0 = i + 1 ↔ i = -1 := by
  rw [eq_comm, add_eq_zero_iff_eq_neg]

theorem sum_inter_word (P : PennerData C D) (x : ZMod m × Curve C D → ℝ) (w : C ⊕ D) :
    ∑ y, x y * P.inter ((0 : ZMod m), Sum.inl w) y = (match w with
      | .inl c => ∑ d, x (0, .inl (.inr d)) * P.cd c d
      | .inr d => ∑ c, x (0, .inl (.inl c)) * P.cd c d
          + (x (0, gam) * P.g₁ d + x (-1, gam) * P.g₂ d)) := by
  rcases w with c | d
  · simp [Fintype.sum_prod_type, Fintype.sum_sum_type, PennerData.inter]
  · simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, PennerData.inter, zero_eq_add_one_iff,
      Nat.cast_add, Nat.cast_ite, Nat.cast_zero, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.sum_const_zero, add_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.sum_comm]
    simp

theorem sum_inter_gam (P : PennerData C D) (x : ZMod m × Curve C D → ℝ) :
    ∑ y, x y * P.inter ((0 : ZMod m), gam) y =
      ∑ d, (x (0, .inl (.inr d)) * P.g₁ d + x (1, .inl (.inr d)) * P.g₂ d) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, PennerData.inter, zero_add,
    Nat.cast_add, Nat.cast_ite, Nat.cast_zero, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_const_zero, add_zero]
  congr 1 <;> · rw [Finset.sum_comm]; simp

/-- The word acts on the first piece only, and needs only the connecting curve before it. -/
theorem vecMul_word (P : PennerData C D) (hm : (-1 : ZMod m) ≠ 0) (l : List (C ⊕ D))
    (x : ZMod m × Curve C D → ℝ) (j : ZMod m) (k : Curve C D) :
    (x ᵥ* (l.map fun w => P.twist ((0 : ZMod m), Sum.inl w)).prod) (j, k) =
      if j = 0 then l.foldl (P.stepTwist (x (-1, gam))) (fun k => x (0, k)) k else x (j, k) := by
  induction l generalizing x with
  | nil => by_cases h : j = 0 <;> simp [h]
  | cons w l ih =>
    rw [List.map_cons, List.prod_cons, ← vecMul_vecMul, ih]
    have h1 : (x ᵥ* P.twist ((0 : ZMod m), Sum.inl w)) (-1, gam) = x (-1, gam) := by
      rw [vecMul_twist, ite_eq_right (by simp [hm]), add_zero]
    have h0 : (fun k => (x ᵥ* P.twist ((0 : ZMod m), Sum.inl w)) (0, k)) =
        P.stepTwist (x (-1, gam)) (fun k => x (0, k)) w := by
      funext k
      rw [vecMul_twist, sum_inter_word]
      by_cases hk : k = Sum.inl w
      · subst hk
        rcases w with c | d <;> simp [PennerData.stepTwist]
      · simp [PennerData.stepTwist, hk]
    rw [h1, h0]
    by_cases h : j = 0
    · simp [h]
    · simp only [h, ite_false]
      rw [vecMul_twist, ite_eq_right (by simp [h]), add_zero]

/-- One application of `M_{φ_m}` to a row vector of weights. -/
theorem vecMul_transition (P : PennerData C D) (hm : 2 ≤ m) (x : ZMod m × Curve C D → ℝ)
    (j : ZMod m) (k : Curve C D) :
    (x ᵥ* P.transition m) (j + 1, k) =
      if j = 0 then P.step (x (-1, gam)) (fun k => x (0, k)) (fun k => x (1, k)) k
      else x (j, k) := by
  have : Fact (1 < m) := ⟨hm⟩
  have h1 : (1 : ZMod m) ≠ 0 := one_ne_zero
  have h1' : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr h1
  rw [PennerData.transition, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_rot, vecMul_twist,
    sum_inter_gam]
  simp only [PennerData.wordMatrix, vecMul_word P h1']
  by_cases h : j = 0
  · subst h
    by_cases hk : k = gam
    · subst hk
      simp [PennerData.step, h1]
    · simp [PennerData.step, hk]
  · simp [h]

/-- The three possible blocks of column sums of `M ^ m`. None mentions `m`. -/
def PennerData.sums₁ (P : PennerData C D) : Curve C D → ℝ := P.step 1 1 1
/-- See `sums₁`. -/
def PennerData.sums₂ (P : PennerData C D) : Curve C D → ℝ := P.step 1 1 P.sums₁
/-- See `sums₁`. -/
def PennerData.sums₃ (P : PennerData C D) : Curve C D → ℝ := P.step (P.sums₁ gam) 1 P.sums₁

/-- After `t < m` steps the first `t` pieces hold `sums₂, …, sums₂, sums₁` and the rest hold `1`. -/
theorem ones_vecMul_pow (P : PennerData C D) (hm : 2 ≤ m) (t : ℕ) (ht : t < m) (i : ℕ)
    (hi : i < m) (k : Curve C D) :
    ((1 : ZMod m × Curve C D → ℝ) ᵥ* P.transition m ^ t) ((i : ZMod m) + 1, k) =
      if t ≤ i then 1 else if i + 1 = t then P.sums₁ k else P.sums₂ k := by
  induction t generalizing i k with
  | zero => simp
  | succ t ih =>
    have ih := ih (by omega)
    rw [pow_succ, ← vecMul_vecMul, vecMul_transition P hm]
    have hcast : ((i : ZMod m) = 0) ↔ i = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hi, fun h => h ▸ dvd_zero _⟩
    by_cases h0 : i = 0
    · subst h0
      have e0 : ∀ k, ((1 : ZMod m × Curve C D → ℝ) ᵥ* P.transition m ^ t) (0, k) = 1 := by
        intro k
        have := ih (m - 1) (by omega) k
        rwa [ite_eq_left (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one,
          zero_sub, neg_add_cancel] at this
      have e1 : ((1 : ZMod m × Curve C D → ℝ) ᵥ* P.transition m ^ t) (-1, gam) = 1 := by
        have := ih (m - 2) (by omega) gam
        rw [ite_eq_left (by omega), Nat.cast_sub (by omega), ZMod.natCast_self] at this
        rw [← this]
        congr 2
        push_cast
        ring
      have e2 := ih 0 (by omega)
      simp only [Nat.cast_zero, zero_add] at e2
      simp only [Nat.cast_zero, ite_true, e0, e1, e2]
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp [PennerData.sums₁, Pi.one_def]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hne : ¬ t ≤ 0 := by omega
        simp only [hne, ite_false]
        change P.step 1 1 _ k = P.step 1 1 _ k
        refine congrFun (P.step_congr 1 1 fun w => ?_) k
        by_cases h1 : 0 + 1 = t
        · simp [← h1]
        · simp only [h1, ite_false]
          exact P.step_inl 1 1 _ _ w
    · rw [ite_eq_right (by rwa [hcast])]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have := ih i (by omega) k
      rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, this]
      simp

/-- **The step on p. 9, exactly.** For every `m ≥ 2`, each column sum of `M_{φ_m} ^ m` is an entry
of one of three vectors that do not depend on `m`. -/
theorem colSum_transition_pow (P : PennerData C D) (hm : 2 ≤ m) (q : ZMod m × Curve C D) :
    ∑ p, (P.transition m ^ m) p q = P.sums₁ q.2 ∨ ∑ p, (P.transition m ^ m) p q = P.sums₂ q.2 ∨
      ∑ p, (P.transition m ^ m) p q = P.sums₃ q.2 := by
  have hsum : ∑ p, (P.transition m ^ m) p q =
      ((1 : ZMod m × Curve C D → ℝ) ᵥ* P.transition m ^ m) q := by
    simp [vecMul, dotProduct]
  rw [hsum]
  obtain ⟨j, k⟩ := q
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i < n + 1, j = ((i : ZMod (n + 1)) + 1) :=
    ⟨(j - 1).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
  have ih := ones_vecMul_pow P hm n (by omega)
  rw [pow_succ, ← vecMul_vecMul, vecMul_transition P hm]
  have hcast : ((i : ZMod (n + 1)) = 0) ↔ i = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hi, fun h => h ▸ dvd_zero _⟩
  by_cases h0 : i = 0
  · subst h0
    right; right
    have e0 : ∀ k, ((1 : ZMod (n + 1) × Curve C D → ℝ) ᵥ* P.transition (n + 1) ^ n) (0, k) = 1 := by
      intro k
      have := ih n (by omega) k
      rwa [ite_eq_left le_rfl, show ((n : ZMod (n + 1)) + 1) = 0 by exact_mod_cast ZMod.natCast_self _]
        at this
    have e1 : ((1 : ZMod (n + 1) × Curve C D → ℝ) ᵥ* P.transition (n + 1) ^ n) (-1, gam) =
        P.sums₁ gam := by
      have := ih (n - 1) (by omega) gam
      rw [ite_eq_right (by omega), ite_eq_left (by omega)] at this
      rw [← this]
      congr 2
      have h : ((n : ZMod (n + 1)) + 1) = 0 := by exact_mod_cast ZMod.natCast_self _
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
      exact (eq_neg_of_add_eq_zero_left h).symm
    have e2 := ih 0 (by omega)
    simp only [Nat.cast_zero, zero_add] at e2
    simp only [Nat.cast_zero, ite_true, e0, e1, e2]
    change P.step _ 1 _ k = P.step _ 1 _ k
    refine congrFun (P.step_congr _ 1 fun w => ?_) k
    rw [ite_eq_right (by omega)]
    split_ifs
    · rfl
    · exact P.step_inl 1 1 _ _ w
  · rw [ite_eq_right (by rwa [hcast])]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have := ih i (by omega) k
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    rw [this, ite_eq_right (by omega)]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- A constant for the paper's `P`: it bounds every column sum of every `M_{φ_m} ^ m`. -/
def PennerData.bound (P : PennerData C D) : ℝ :=
  1 + ∑ k, (|P.sums₁ k| + |P.sums₂ k| + |P.sums₃ k|)

theorem PennerData.one_le_bound (P : PennerData C D) : 1 ≤ P.bound := by
  unfold PennerData.bound
  have : 0 ≤ ∑ k, (|P.sums₁ k| + |P.sums₂ k| + |P.sums₃ k|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

/-- The column sums of `M_{φ_m} ^ m` are bounded by a constant that does not depend on `m`. -/
theorem colSum_transition_pow_le (P : PennerData C D) (hm : 2 ≤ m) (q : ZMod m × Curve C D) :
    ∑ p, (P.transition m ^ m) p q ≤ P.bound := by
  have h := Finset.single_le_sum (f := fun k => |P.sums₁ k| + |P.sums₂ k| + |P.sums₃ k|)
    (fun _ _ => by positivity) (Finset.mem_univ q.2)
  unfold PennerData.bound
  have a1 := le_abs_self (P.sums₁ q.2)
  have a2 := le_abs_self (P.sums₂ q.2)
  have a3 := le_abs_self (P.sums₃ q.2)
  have b1 := abs_nonneg (P.sums₁ q.2)
  have b2 := abs_nonneg (P.sums₂ q.2)
  have b3 := abs_nonneg (P.sums₃ q.2)
  rcases colSum_transition_pow P hm q with e | e | e <;> rw [e] <;> linarith

end ValdiviaPenner
