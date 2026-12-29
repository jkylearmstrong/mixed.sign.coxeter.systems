/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ValdiviaPenner.Model
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The transition matrix over the natural numbers

`transitionNat` is the same matrix with entries in `ℕ`, so Lean can evaluate it, and
`transition_eq_map` proves that it is the matrix of `Model.lean`. `checks/compare_with_lean.py`
compares its values with a Python implementation written from the paper.
-/

open Matrix

namespace ValdiviaPenner

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

/-- `PennerData.twist` with entries in `ℕ`. -/
def PennerData.twistNat (P : PennerData C D) {m : ℕ} (x : ZMod m × Curve C D) :
    Matrix (ZMod m × Curve C D) (ZMod m × Curve C D) ℕ :=
  Matrix.of fun y z => (if y = z then 1 else 0) + (if z = x then P.inter x y else 0)

/-- `rot` with entries in `ℕ`. -/
def rotNat (C D : Type*) [DecidableEq C] [DecidableEq D] (m : ℕ) :
    Matrix (ZMod m × Curve C D) (ZMod m × Curve C D) ℕ :=
  Matrix.of fun y z => if z = (y.1 + 1, y.2) then 1 else 0

/-- `PennerData.transition` with entries in `ℕ`. -/
def PennerData.transitionNat (P : PennerData C D) (m : ℕ) [NeZero m] :
    Matrix (ZMod m × Curve C D) (ZMod m × Curve C D) ℕ :=
  (P.word.map fun w => P.twistNat ((0 : ZMod m), Sum.inl w)).prod *
    P.twistNat ((0 : ZMod m), gam) * rotNat C D m

theorem PennerData.transition_eq_map (P : PennerData C D) (m : ℕ) [NeZero m] :
    P.transition m = (P.transitionNat m).map ((↑) : ℕ → ℝ) := by
  have hmul : ∀ A B : Matrix (ZMod m × Curve C D) (ZMod m × Curve C D) ℕ,
      (A * B).map ((↑) : ℕ → ℝ) = A.map (↑) * B.map (↑) := fun A B =>
    Matrix.map_mul (f := Nat.castRingHom ℝ)
  have htwist : ∀ x : ZMod m × Curve C D,
      P.twist x = (P.twistNat x).map ((↑) : ℕ → ℝ) := fun x => by
    ext y z
    simp [PennerData.twist, PennerData.twistNat]
  have hrot : rot C D m = (rotNat C D m).map ((↑) : ℕ → ℝ) := by
    ext y z
    simp [rot, rotNat]
  have hword : ∀ l : List (C ⊕ D), (l.map fun w => P.twist ((0 : ZMod m), Sum.inl w)).prod =
      ((l.map fun w => P.twistNat ((0 : ZMod m), Sum.inl w)).prod).map ((↑) : ℕ → ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons w l ih =>
      rw [List.map_cons, List.prod_cons, ih, htwist, List.map_cons, List.prod_cons, hmul]
  rw [PennerData.transition, PennerData.wordMatrix, PennerData.transitionNat, hmul, hmul, hword,
    htwist, hrot]

end ValdiviaPenner
