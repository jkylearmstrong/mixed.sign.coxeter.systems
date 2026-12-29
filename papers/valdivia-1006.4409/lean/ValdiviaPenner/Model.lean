/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The matrix model of a Penner sequence

A. D. Valdivia, *Sequences of pseudo-Anosov mapping classes and their asymptotic behavior*,
arXiv:1006.4409v3, Sections 3 and 4.

The paper builds surfaces `F_m` from `m` copies of one piece, picks multicurves `C` and `D` on a
piece and a connecting curve `γ`, and studies `φ_m = ρ d_γ ω`. Its proofs use the curves only
through their intersection numbers. `PennerData` records those numbers, and `transition` is the
matrix of `φ_m` on the span of the curves, computed from Lemma 3.4 and the rotation `ρ`.

Conventions, all read off the matrices printed on pp. 7-8:
* pieces are numbered by `ZMod m`, so the paper's `Σ₁` is piece `0` and `Σ₂` is piece `1`;
* the row of `y` holds the image of `μ_y`, so `ρ d_γ ω` (apply `ω` first) is `ω * d_γ * ρ`.

Nothing here is about surfaces. That `transition` is the transition matrix of `φ_m`, and that its
spectral radius is the dilatation, is Lemmas 3.3-3.4 and the text of the paper, not Lean.
-/

open Matrix

namespace ValdiviaPenner

/-- The curves on one piece: `C`, then `D`, then the connecting curve `γ`. -/
abbrev Curve (C D : Type*) := (C ⊕ D) ⊕ Unit

/-- The connecting curve. -/
abbrev gam {C D : Type*} : Curve C D := Sum.inr ()

/-- The intersection numbers behind Definition 3.2. `C ∪ ρ(C) ∪ γ` is a multicurve, so `γ` meets
only `D` and `ρ(D)`. The same data are used for every `m`. -/
structure PennerData (C D : Type*) where
  /-- `i(c, d)` on one piece -/
  cd : C → D → ℕ
  /-- `i(γ, d)` for `d` in the first piece -/
  g₁ : D → ℕ
  /-- `i(γ, ρ d)` for `d` in the first piece -/
  g₂ : D → ℕ
  /-- the word `ω`: which curve of `C ∪ D` each Dehn twist is about. The sign of the twist is
  forced: positive on `C`, negative on `D` -/
  word : List (C ⊕ D)

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

/-- The intersection number of two curves of `J_m = ⋃ ρⁱ(C ∪ D ∪ γ)` on `F_m`. -/
def PennerData.inter (P : PennerData C D) {m : ℕ} :
    ZMod m × Curve C D → ZMod m × Curve C D → ℕ
  | (i, .inl (.inl c)), (j, .inl (.inr d)) => if i = j then P.cd c d else 0
  | (i, .inl (.inr d)), (j, .inl (.inl c)) => if i = j then P.cd c d else 0
  | (i, .inr _), (j, .inl (.inr d)) =>
      (if j = i then P.g₁ d else 0) + (if j = i + 1 then P.g₂ d else 0)
  | (i, .inl (.inr d)), (j, .inr _) =>
      (if i = j then P.g₁ d else 0) + (if i = j + 1 then P.g₂ d else 0)
  | _, _ => 0

theorem PennerData.inter_comm (P : PennerData C D) {m : ℕ} (x y : ZMod m × Curve C D) :
    P.inter x y = P.inter y x := by
  obtain ⟨i, (c | d) | u⟩ := x <;> obtain ⟨j, (c' | d') | u'⟩ := y <;>
    simp [PennerData.inter, eq_comm]

/-- **Lemma 3.4** as a matrix: the twist about `x` sends `μ_y` to `μ_y + i(x, y) μ_x`. -/
def PennerData.twist (P : PennerData C D) {m : ℕ} (x : ZMod m × Curve C D) :
    Matrix (ZMod m × Curve C D) (ZMod m × Curve C D) ℝ :=
  fun y z => (if y = z then 1 else 0) + (if z = x then (P.inter x y : ℝ) else 0)

/-- The rotation `ρ`, which moves every curve to the next piece (`M_ρ`, p. 7). -/
def rot (C D : Type*) [DecidableEq C] [DecidableEq D] (m : ℕ) :
    Matrix (ZMod m × Curve C D) (ZMod m × Curve C D) ℝ :=
  fun y z => if z = (y.1 + 1, y.2) then 1 else 0

variable {m : ℕ} [NeZero m]

/-- `M_ω` (p. 8): the product of the twists of the word, all on the first piece. -/
def PennerData.wordMatrix (P : PennerData C D) (m : ℕ) [NeZero m] :
    Matrix (ZMod m × Curve C D) (ZMod m × Curve C D) ℝ :=
  (P.word.map fun w => P.twist ((0 : ZMod m), Sum.inl w)).prod

/-- `M_{φ_m}` (p. 8): the transition matrix of `φ_m = ρ d_γ ω`. -/
def PennerData.transition (P : PennerData C D) (m : ℕ) [NeZero m] :
    Matrix (ZMod m × Curve C D) (ZMod m × Curve C D) ℝ :=
  P.wordMatrix m * P.twist ((0 : ZMod m), gam) * rot C D m

theorem PennerData.twist_nonneg (P : PennerData C D) (x y z : ZMod m × Curve C D) :
    0 ≤ P.twist x y z := by
  unfold PennerData.twist
  split_ifs <;> simp [add_nonneg]

theorem rot_nonneg (y z : ZMod m × Curve C D) : 0 ≤ rot C D m y z := by
  unfold rot
  split_ifs <;> simp

theorem mul_entries_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (i j : ι) : 0 ≤ (A * B) i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

theorem PennerData.wordMatrix_nonneg (P : PennerData C D) (y z : ZMod m × Curve C D) :
    0 ≤ P.wordMatrix m y z := by
  unfold PennerData.wordMatrix
  induction P.word generalizing y z with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> simp
  | cons w l ih => exact mul_entries_nonneg (P.twist_nonneg _) ih y z

/-- The transition matrix is nonnegative. -/
theorem PennerData.transition_nonneg (P : PennerData C D) (y z : ZMod m × Curve C D) :
    0 ≤ P.transition m y z :=
  mul_entries_nonneg (mul_entries_nonneg P.wordMatrix_nonneg (P.twist_nonneg _)) rot_nonneg y z

end ValdiviaPenner
