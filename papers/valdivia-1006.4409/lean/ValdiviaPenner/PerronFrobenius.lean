/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ValdiviaPenner.Model
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Lemma 3.5: the transition matrix is Perron-Frobenius for `m ≥ 2`

The paper calls a nonnegative matrix Perron-Frobenius when some power of it is positive. Mathlib
calls this `Matrix.IsPrimitive`. The proof follows the paper: `φ_m ^ m` twists once about every
curve of `J_m`, and `J_m` is connected. It also gives the paper's exponent, `m² (r + s + 1)`.
-/

open Matrix

namespace ValdiviaPenner

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

/-- What Lemma 3.5 uses of "`C ∪ D` fills a connected piece, `J` fills `F_∞`, and `ω` is
pseudo-Anosov": the curves `C ∪ D` are connected through intersections, `γ` meets a curve of `D`
in each of its two pieces, and every curve of `C ∪ D` occurs in the word. -/
structure PennerData.Fills (P : PennerData C D) : Prop where
  /-- `C ∪ D` is connected through intersections -/
  connected : ∀ a b : C ⊕ D, Relation.ReflTransGen
    (fun a b => match a, b with
      | .inl c, .inr d => 0 < P.cd c d
      | .inr d, .inl c => 0 < P.cd c d
      | _, _ => False) a b
  /-- `γ` meets `D` -/
  g₁_pos : ∃ d, 0 < P.g₁ d
  /-- `γ` meets `ρ(D)` -/
  g₂_pos : ∃ d, 0 < P.g₂ d
  /-- every twist occurs in `ω` -/
  mem_word : ∀ w, w ∈ P.word

theorem mul_pos_entry {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) {i j k : ι} (h1 : 0 < A i j) (h2 : 0 < B j k) : 0 < (A * B) i k :=
  Finset.sum_pos' (fun l _ => mul_nonneg (hA i l) (hB l k)) ⟨j, Finset.mem_univ j, mul_pos h1 h2⟩

theorem pow_entries_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : ι) : 0 ≤ (A ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ]
    exact mul_entries_nonneg ih hA i j

theorem pow_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < A i i) (n : ℕ) (i : ι) : 0 < (A ^ n) i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact mul_pos_entry (pow_entries_nonneg hA n) hA ih (hd i)

variable {m : ℕ} [NeZero m]

theorem twist_diag_pos (P : PennerData C D) (x y : ZMod m × Curve C D) : 0 < P.twist x y y := by
  have : (0 : ℝ) ≤ if y = x then (P.inter x y : ℝ) else 0 := by split_ifs <;> simp
  simp only [PennerData.twist, ite_true]
  linarith

theorem twist_pos (P : PennerData C D) {x y : ZMod m × Curve C D}
    (h : y = x ∨ 0 < P.inter x y) : 0 < P.twist x y x := by
  rcases h with rfl | h
  · exact twist_diag_pos P _ _
  · have h' : (0 : ℝ) < P.inter x y := by exact_mod_cast h
    have : (0 : ℝ) ≤ if y = x then (1 : ℝ) else 0 := by split_ifs <;> simp
    simp only [PennerData.twist, ite_true]
    linarith

theorem word_pos (P : PennerData C D) (l : List (C ⊕ D)) :
    (∀ y z, 0 ≤ (l.map fun w => P.twist ((0 : ZMod m), Sum.inl w)).prod y z) ∧
    (∀ y, 0 < (l.map fun w => P.twist ((0 : ZMod m), Sum.inl w)).prod y y) ∧
    ∀ w ∈ l, ∀ y, 0 < P.inter ((0 : ZMod m), Sum.inl w) y →
      0 < (l.map fun w => P.twist ((0 : ZMod m), Sum.inl w)).prod y (0, Sum.inl w) := by
  induction l with
  | nil =>
    refine ⟨fun y z => ?_, fun y => by simp, by simp⟩
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> simp
  | cons a l ih =>
    obtain ⟨h0, hd, hw⟩ := ih
    refine ⟨mul_entries_nonneg (P.twist_nonneg _) h0,
      fun y => mul_pos_entry (P.twist_nonneg _) h0 (twist_diag_pos P _ y) (hd y), ?_⟩
    intro w hmem y hy
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact mul_pos_entry (P.twist_nonneg _) h0 (twist_pos P (Or.inr hy)) (hd _)
    · exact mul_pos_entry (P.twist_nonneg _) h0 (twist_diag_pos P _ y) (hw w hmem y hy)

/-- `M` has a positive entry from `y` to `ρ(x)` whenever `x` lies in the first piece and is `y`
or meets `y`. -/
theorem transition_pos (P : PennerData C D) (hw : ∀ w, w ∈ P.word) {y x : ZMod m × Curve C D}
    (h : y = x ∨ (x.1 = 0 ∧ 0 < P.inter x y)) : 0 < P.transition m y (x.1 + 1, x.2) := by
  obtain ⟨h0, hd, hword⟩ := word_pos (m := m) P P.word
  have hrot : 0 < rot C D m x (x.1 + 1, x.2) := by simp [rot]
  refine mul_pos_entry (mul_entries_nonneg h0 (P.twist_nonneg _)) rot_nonneg ?_ hrot
  rcases h with rfl | ⟨hx, hxy⟩
  · exact mul_pos_entry h0 (P.twist_nonneg _) (hd y) (twist_diag_pos P _ y)
  · obtain ⟨j, w | u⟩ := x <;> obtain rfl : j = 0 := hx
    · exact mul_pos_entry h0 (P.twist_nonneg _) (hword w (hw w) y hxy) (twist_diag_pos P _ _)
    · exact mul_pos_entry h0 (P.twist_nonneg _) (hd y) (twist_pos P (Or.inr hxy))

theorem transition_pow_shift (P : PennerData C D) (hw : ∀ w, w ∈ P.word) (n : ℕ)
    (y : ZMod m × Curve C D) : 0 < (P.transition m ^ n) y (y.1 + n, y.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := transition_pos P hw (y := (y.1 + (n : ZMod m), y.2)) (Or.inl rfl)
    refine mul_pos_entry (pow_entries_nonneg P.transition_nonneg n) P.transition_nonneg ih ?_
    simpa [add_assoc] using this

/-- Intersection numbers are invariant under the rotation. -/
theorem inter_shift (P : PennerData C D) (a : ZMod m) (x y : ZMod m × Curve C D) :
    P.inter (x.1 + a, x.2) (y.1 + a, y.2) = P.inter x y := by
  obtain ⟨i, (c | d) | u⟩ := x <;> obtain ⟨j, (c' | d') | u'⟩ := y <;>
    simp [PennerData.inter, add_right_comm _ a 1]

/-- `φ_m ^ m` twists about every curve of `J_m`: the entry of `M ^ m` from `y` to `x` is positive
whenever `x` is `y` or meets `y`. -/
theorem transition_pow_m_pos (P : PennerData C D) (hw : ∀ w, w ∈ P.word)
    {y x : ZMod m × Curve C D} (h : y = x ∨ 0 < P.inter x y) : 0 < (P.transition m ^ m) y x := by
  have hk : (-x.1).val < m := ZMod.val_lt _
  have hcast : (((-x.1).val : ℕ) : ZMod m) = -x.1 := ZMod.natCast_zmod_val _
  have h1 := transition_pow_shift P hw (-x.1).val y
  rw [hcast] at h1
  have h2 : 0 < P.transition m (y.1 + -x.1, y.2) (x.1 + -x.1 + 1, x.2) := by
    refine transition_pos P hw (x := (x.1 + -x.1, x.2)) ?_
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨by simp, by rwa [inter_shift]⟩
  have h3 := transition_pow_shift P hw (m - 1 - (-x.1).val) (x.1 + -x.1 + 1, x.2)
  have hend : x.1 + -x.1 + 1 + ((m - 1 - (-x.1).val : ℕ) : ZMod m) = x.1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hcast, ZMod.natCast_self]
    push_cast
    ring
  simp only [hend] at h3
  have hpow : P.transition m ^ m = P.transition m ^ (-x.1).val * P.transition m *
      P.transition m ^ (m - 1 - (-x.1).val) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hpow]
  exact mul_pos_entry (mul_entries_nonneg (pow_entries_nonneg P.transition_nonneg _)
    P.transition_nonneg) (pow_entries_nonneg P.transition_nonneg _)
    (mul_pos_entry (pow_entries_nonneg P.transition_nonneg _) P.transition_nonneg h1 h2) h3

/-- The intersection graph of the curves `J_m` on `F_m`. -/
def PennerData.graph (P : PennerData C D) (m : ℕ) : SimpleGraph (ZMod m × Curve C D) where
  Adj x y := x ≠ y ∧ 0 < P.inter x y
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [P.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `J_m` is connected. -/
theorem PennerData.Fills.graph_connected {P : PennerData C D} (h : P.Fills) :
    (P.graph m).Connected := by
  obtain ⟨d₁, hd₁⟩ := h.g₁_pos
  obtain ⟨d₂, hd₂⟩ := h.g₂_pos
  have base : ∀ (i : ZMod m) (a b : C ⊕ D), (P.graph m).Reachable (i, .inl a) (i, .inl b) := by
    intro i a b
    induction h.connected a b with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rcases b with b | b <;> rcases c with c | c <;> simp only at hbc <;>
        first | exact ⟨by simp, by simpa [PennerData.inter] using hbc⟩
  have hg : ∀ (i : ZMod m) (a : C ⊕ D), (P.graph m).Reachable (i, gam) (i, .inl a) := by
    intro i a
    refine (SimpleGraph.Adj.reachable (show (P.graph m).Adj (i, gam) (i, .inl (.inr d₁)) from
      ⟨by simp, ?_⟩)).trans (base i _ a)
    simp only [PennerData.inter, ite_true]
    omega
  have hs : ∀ (i : ZMod m) (a : C ⊕ D), (P.graph m).Reachable (i, gam) (i + 1, .inl a) := by
    intro i a
    refine (SimpleGraph.Adj.reachable (show (P.graph m).Adj (i, gam) (i + 1, .inl (.inr d₂)) from
      ⟨by simp, ?_⟩)).trans (base (i + 1) _ a)
    simp only [PennerData.inter, ite_true]
    omega
  have hz : ∀ n : ℕ, (P.graph m).Reachable ((0 : ZMod m), gam) ((n : ZMod m), gam) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hs (n : ZMod m) (.inr d₁)
      have h2 := hg ((n : ZMod m) + 1) (.inr d₁)
      rw [Nat.cast_succ]
      exact ih.trans (h1.trans h2.symm)
  have all : ∀ x, (P.graph m).Reachable ((0 : ZMod m), gam) x := by
    rintro ⟨i, a | u⟩
    · have := hz i.val
      rw [ZMod.natCast_zmod_val] at this
      exact this.trans (hg i a)
    · have := hz i.val
      rwa [ZMod.natCast_zmod_val] at this
  have : Nonempty (ZMod m × Curve C D) := ⟨(0, gam)⟩
  exact SimpleGraph.Connected.mk fun x y => (all x).symm.trans (all y)

theorem walk_pos (P : PennerData C D) (hw : ∀ w, w ∈ P.word) {x y : ZMod m × Curve C D}
    (p : (P.graph m).Walk x y) : 0 < ((P.transition m ^ m) ^ p.length) x y := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ']
    refine mul_pos_entry (pow_entries_nonneg P.transition_nonneg _)
      (pow_entries_nonneg (pow_entries_nonneg P.transition_nonneg _) _) ?_ ih
    exact transition_pow_m_pos P hw (Or.inr (by rw [P.inter_comm]; exact h.2))

/-- **Lemma 3.5**, with the paper's exponent: `M_{φ_m} ^ (m² (r + s + 1))` is strictly positive,
where `r = #C` and `s = #D`. -/
theorem transition_pow_pos {P : PennerData C D} (h : P.Fills) (x y : ZMod m × Curve C D) :
    0 < (P.transition m ^ (m ^ 2 * (Fintype.card C + Fintype.card D + 1))) x y := by
  classical
  obtain ⟨p, hp⟩ := (h.graph_connected (m := m)).exists_isPath x y
  have hlen := hp.length_lt
  have hcard : Fintype.card (ZMod m × Curve C D) =
      m * (Fintype.card C + Fintype.card D + 1) := by
    simp [Fintype.card_prod, Fintype.card_sum, ZMod.card]
  have hexp : m ^ 2 * (Fintype.card C + Fintype.card D + 1) = m * (p.length +
      (Fintype.card (ZMod m × Curve C D) - p.length)) := by
    rw [Nat.add_sub_cancel' hlen.le, hcard]
    ring
  have hnn := pow_entries_nonneg (P.transition_nonneg (m := m)) m
  rw [hexp, pow_mul, pow_add]
  exact mul_pos_entry (pow_entries_nonneg hnn _) (pow_entries_nonneg hnn _)
    (walk_pos P h.mem_word p)
    (pow_diag_pos hnn (fun i => transition_pow_m_pos P h.mem_word (Or.inl rfl)) _ y)

/-- **Lemma 3.5**: the transition matrix of `φ_m` is Perron-Frobenius (Mathlib's
`Matrix.IsPrimitive`). -/
theorem transition_isPrimitive {P : PennerData C D} (h : P.Fills) :
    (P.transition m).IsPrimitive :=
  ⟨P.transition_nonneg, _, Nat.mul_pos (pow_pos (NeZero.pos m) 2) (Nat.succ_pos _),
    transition_pow_pos h⟩

end ValdiviaPenner
