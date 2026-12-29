/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibDraft.Howlett
public import MathlibDraft.ProductFormula
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Howlett's theorem from the product formula

`howlett_of_product_formula` is Theorem 1.1 of the dissertation, a second proof from
`ProductFormula.triangular_mul_prod`. It has its own file so that `ProductFormula` depends only on
Mathlib.
-/

open Matrix

namespace MixedSignCoxeter

namespace ProductFormula

variable {K : Type*} [Field K] {n : ℕ}

/-- With `U + Uᵀ = B`, the node maps for `c = 1` are the reflections of `B`. -/
theorem node_howlettU [NeZero (2 : K)] (S : ReflectionSystem (Fin n) K) (i : Fin n) :
    node (ReflectionSystem.howlettU S.B) 1 i = ReflectionSystem.reflectionMatrix S.B i := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hB := S.B_diag_ne_zero i
  rw [node, one_smul, ReflectionSystem.howlettU_add_transpose]
  ext r c
  by_cases h : r = i
  · subst h
    simp [Matrix.one_apply, vecMulVec_apply]
    field_simp
  · simp [Matrix.one_apply, vecMulVec_apply, h]

/-- **Theorem 1.1 of the dissertation** as a special case of the product formula. -/
theorem howlett_of_product_formula [NeZero (2 : K)] (S : ReflectionSystem (Fin n) K) :
    ReflectionSystem.howlettU S.B * (List.ofFn (ReflectionSystem.reflectionMatrix S.B)).prod =
      -(ReflectionSystem.howlettU S.B)ᵀ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h := triangular_mul_prod (ReflectionSystem.howlettU S.B) 1
    (fun i j hij => by simp [not_lt_of_gt hij, ne_of_gt hij])
    (fun i => by simpa using ⟨S.B_diag_ne_zero i, h2⟩)
  rw [one_smul, funext (node_howlettU S)] at h
  exact h

end ProductFormula

end MixedSignCoxeter
