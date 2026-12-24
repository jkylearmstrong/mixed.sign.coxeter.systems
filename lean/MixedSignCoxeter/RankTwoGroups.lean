/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import MixedSignCoxeter.RankTwo
public import MixedSignCoxeter.RootPositivity
public import MixedSignCoxeter.FiniteReduction

@[expose] public section

/-!
# Rank-2 Reflection Groups as Abstract Groups

The rank-2 group `W(S)` is dihedral: if `s₀ s₁` has order `N` (`N = 0` for infinite order),
then `W(S) ≃* DihedralGroup N` with `s₀ ↦ sr 0` and `s₁ ↦ sr 1`. Computing `N` for both sign
patterns compares the classical group `W(+, +)[m]` with the mixed one `W(+, -)[m]`.

## Main results
* `rank2MulEquivDihedral`: `DihedralGroup (orderOf (s₀ s₁)) ≃* W(S)` for any rank-2 system.
* `orderOf_rank2_classical`: in `W(+, +)[m]`, `s₀ s₁` has order exactly `m` (`0` for `m = ∞`).
* `orderOf_rank2_mixed`: in `W(+, -)[m]` with `m ≠ 2`, `s₀ s₁` has infinite order.
* `rank2_mixed_to_classical_quotient`: for `3 ≤ m < ∞`, sending generators to generators is a
  surjective homomorphism `W(+, -)[m] →* W(+, +)[m]` whose kernel consists of the integer powers
  of `(s₀ s₁)^m`.
* `rank2_inf_mixed_equiv_classical`: for `m = ∞` it is an isomorphism.
* `rank2_inf_mixed_not_conjugate_classical`: for `m = ∞` no change of basis carries one matrix
  group to the other (by traces).
-/

open Matrix

namespace ReflectionSystem

variable (S : ReflectionSystem 2)

/-- The generator `sᵢ` as a unit of the matrix ring. -/
noncomputable def reflectionUnit (i : Fin 2) : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  ⟨reflectionMatrix S.B i, reflectionMatrix S.B i, reflectionMatrix_mul_self S i,
    reflectionMatrix_mul_self S i⟩

lemma reflectionUnit_mul_self (i : Fin 2) : S.reflectionUnit i * S.reflectionUnit i = 1 :=
  Units.ext (reflectionMatrix_mul_self S i)

/-- The rotation `s₀ s₁` as a unit. -/
noncomputable def rotationUnit : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  S.reflectionUnit 0 * S.reflectionUnit 1

/-- The order of `s₀ s₁`, with `0` for infinite order. -/
noncomputable def rotationOrder : ℕ :=
  orderOf (reflectionMatrix S.B 0 * reflectionMatrix S.B 1)

lemma orderOf_rotationUnit : orderOf S.rotationUnit = S.rotationOrder :=
  (orderOf_units (y := S.rotationUnit)).symm

lemma reflectionUnit_conj_zpow (k : ℤ) :
    S.rotationUnit ^ k * S.reflectionUnit 0 = S.reflectionUnit 0 * S.rotationUnit ^ (-k) := by
  have h0 : (S.reflectionUnit 0)⁻¹ = S.reflectionUnit 0 :=
    inv_eq_of_mul_eq_one_left (S.reflectionUnit_mul_self 0)
  have h1 : (S.reflectionUnit 1)⁻¹ = S.reflectionUnit 1 :=
    inv_eq_of_mul_eq_one_left (S.reflectionUnit_mul_self 1)
  have hconj : S.reflectionUnit 0 * S.rotationUnit * (S.reflectionUnit 0)⁻¹ =
      S.rotationUnit⁻¹ := by
    rw [rotationUnit, _root_.mul_inv_rev, h0, h1, ← mul_assoc, S.reflectionUnit_mul_self 0, one_mul]
  have h := conj_zpow (a := S.reflectionUnit 0) (b := S.rotationUnit) (i := -k)
  rw [hconj, inv_zpow', neg_neg] at h
  rw [h, inv_mul_cancel_right]

/-- Powers of `s₀ s₁`, indexed by `ZMod (rotationOrder S)`. -/
noncomputable def rotationPow (i : ZMod S.rotationOrder) : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  S.rotationUnit ^ (i.cast : ℤ)

lemma rotationPow_intCast (k : ℤ) :
    S.rotationPow (k : ZMod S.rotationOrder) = S.rotationUnit ^ k := by
  rw [rotationPow, zpow_eq_zpow_iff_modEq, orderOf_rotationUnit,
    ← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast]

/-- The homomorphism `DihedralGroup N →* GL₂` with `sr 0 ↦ s₀`, `sr 1 ↦ s₁`, `r 1 ↦ s₀ s₁`. -/
noncomputable def dihedralHom :
    DihedralGroup S.rotationOrder →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  toFun
    | .r i => S.rotationPow i
    | .sr i => S.reflectionUnit 0 * S.rotationPow i
  map_one' := by
    rw [DihedralGroup.one_def]
    simpa using S.rotationPow_intCast 0
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i <;>
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective j
    · simp only [DihedralGroup.r_mul_r]
      rw [← Int.cast_add]
      simp only [rotationPow_intCast, zpow_add]
    · simp only [DihedralGroup.r_mul_sr]
      rw [← Int.cast_sub]
      simp only [rotationPow_intCast]
      rw [← mul_assoc, reflectionUnit_conj_zpow, mul_assoc, ← zpow_add]
      congr 2
      ring
    · simp only [DihedralGroup.sr_mul_r]
      rw [← Int.cast_add]
      simp only [rotationPow_intCast, zpow_add, mul_assoc]
    · simp only [DihedralGroup.sr_mul_sr]
      rw [← Int.cast_sub]
      simp only [rotationPow_intCast]
      rw [mul_assoc, ← mul_assoc (S.rotationUnit ^ a), reflectionUnit_conj_zpow, mul_assoc,
        ← mul_assoc, S.reflectionUnit_mul_self 0, one_mul, ← zpow_add]
      congr 1
      ring

lemma dihedralHom_r_intCast (k : ℤ) :
    S.dihedralHom (.r (k : ZMod S.rotationOrder)) = S.rotationUnit ^ k :=
  S.rotationPow_intCast k

lemma dihedralHom_sr_intCast (k : ℤ) :
    S.dihedralHom (.sr (k : ZMod S.rotationOrder)) =
      S.reflectionUnit 0 * S.rotationUnit ^ k :=
  congrArg (S.reflectionUnit 0 * ·) (S.rotationPow_intCast k)

lemma dihedralHom_sr_zero : S.dihedralHom (.sr 0) = S.reflectionUnit 0 := by
  simpa using S.dihedralHom_sr_intCast 0

lemma dihedralHom_sr_one : S.dihedralHom (.sr 1) = S.reflectionUnit 1 := by
  have h := S.dihedralHom_sr_intCast 1
  rw [Int.cast_one, zpow_one, rotationUnit, ← mul_assoc, S.reflectionUnit_mul_self 0,
    one_mul] at h
  exact h

lemma dihedralHom_injective : Function.Injective S.dihedralHom := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h <;> obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  · rw [dihedralHom_r_intCast, ← orderOf_dvd_iff_zpow_eq_one, orderOf_rotationUnit,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rw [h, DihedralGroup.r_zero]
  · -- a reflection has determinant `-1`
    exfalso
    rw [dihedralHom_sr_intCast] at h
    have hd := congrArg (Units.map (Matrix.detMonoidHom (n := Fin 2) (R := ℝ))) h
    have hdet : ∀ j, Units.map (Matrix.detMonoidHom (n := Fin 2) (R := ℝ))
        (S.reflectionUnit j) = -1 := fun j => Units.ext (by
      simpa [reflectionUnit] using det_reflectionMatrix S j)
    rw [map_mul, map_zpow, rotationUnit, map_mul, hdet, hdet, map_one] at hd
    have := congrArg Units.val hd
    norm_num at this

lemma dihedralHom_val_mem (x : DihedralGroup S.rotationOrder) :
    (S.dihedralHom x : Matrix (Fin 2) (Fin 2) ℝ) ∈ S.W_group := by
  have hgen : ∀ i, (S.reflectionUnit i : Matrix (Fin 2) (Fin 2) ℝ) ∈ S.W_group :=
    fun i => Submonoid.subset_closure ⟨i, rfl⟩
  have hinv : S.rotationUnit⁻¹ = S.reflectionUnit 1 * S.reflectionUnit 0 := by
    rw [rotationUnit, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_left (S.reflectionUnit_mul_self 0),
      inv_eq_of_mul_eq_one_left (S.reflectionUnit_mul_self 1)]
  have hz : ∀ k : ℤ, ((S.rotationUnit ^ k : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℝ) ∈ S.W_group := by
    intro k
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_mem (mul_mem (hgen 0) (hgen 1)) n
    · rw [zpow_neg, zpow_natCast, ← inv_pow, hinv, Units.val_pow_eq_pow_val]
      exact pow_mem (mul_mem (hgen 1) (hgen 0)) n
  rcases x with i | i <;> obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  · rw [dihedralHom_r_intCast]; exact hz k
  · rw [dihedralHom_sr_intCast, Units.val_mul]; exact mul_mem (hgen 0) (hz k)

/-- **Rank-2 reflection groups are dihedral**: for any rank-2 reflection system `S`,
`W(S) ≅ DihedralGroup N` where `N` is the order of `s₀ s₁` (`N = 0` when it is infinite, and
`DihedralGroup 0` is the infinite dihedral group). Any signs and any real off-diagonal entry. -/
noncomputable def rank2MulEquivDihedral : DihedralGroup S.rotationOrder ≃* S.W_group :=
  MulEquiv.ofBijective
    (((Units.coeHom _).comp S.dihedralHom).codRestrict S.W_group S.dihedralHom_val_mem) (by
    constructor
    · intro x y h
      exact S.dihedralHom_injective (Units.ext (congrArg Subtype.val h))
    · rintro ⟨w, hw⟩
      suffices h : ∃ x, (S.dihedralHom x : Matrix (Fin 2) (Fin 2) ℝ) = w by
        obtain ⟨x, hx⟩ := h
        exact ⟨x, Subtype.ext hx⟩
      induction hw using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        · exact ⟨.sr 0, congrArg Units.val S.dihedralHom_sr_zero⟩
        · exact ⟨.sr 1, congrArg Units.val S.dihedralHom_sr_one⟩
      | one => exact ⟨1, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a * b, by simp⟩)

lemma rank2MulEquivDihedral_val (x : DihedralGroup S.rotationOrder) :
    ((S.rank2MulEquivDihedral x : S.W_group) : Matrix (Fin 2) (Fin 2) ℝ) = S.dihedralHom x := rfl

/-- The generator `sᵢ` as an element of `W(S)`. -/
noncomputable def generator (i : Fin 2) : S.W_group :=
  ⟨reflectionMatrix S.B i, Submonoid.subset_closure ⟨i, rfl⟩⟩

lemma rank2MulEquivDihedral_sr_zero : S.rank2MulEquivDihedral (.sr 0) = S.generator 0 :=
  Subtype.ext (congrArg Units.val S.dihedralHom_sr_zero)

lemma rank2MulEquivDihedral_sr_one : S.rank2MulEquivDihedral (.sr 1) = S.generator 1 :=
  Subtype.ext (congrArg Units.val S.dihedralHom_sr_one)

lemma rank2MulEquivDihedral_r_one :
    S.rank2MulEquivDihedral (.r 1) = S.generator 0 * S.generator 1 := by
  rw [← rank2MulEquivDihedral_sr_zero, ← rank2MulEquivDihedral_sr_one, ← map_mul,
    DihedralGroup.sr_mul_sr, sub_zero]

/-- The map `DihedralGroup 0 →* DihedralGroup N` reducing indices mod `N`. -/
def dihedralReduce (N : ℕ) : DihedralGroup 0 →* DihedralGroup N where
  toFun
    | .r i => .r (@Int.cast (ZMod N) _ i)
    | .sr i => .sr (@Int.cast (ZMod N) _ i)
  map_one' := by
    rw [DihedralGroup.one_def, DihedralGroup.one_def]
    exact congrArg DihedralGroup.r Int.cast_zero
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg DihedralGroup.r (Int.cast_add i j)
    · exact congrArg DihedralGroup.sr (Int.cast_sub j i)
    · exact congrArg DihedralGroup.sr (Int.cast_add i j)
    · exact congrArg DihedralGroup.r (Int.cast_sub j i)

/-- **Rank-2 quotient map**: if `s₀ s₁` has infinite order in `W(S)`, then for every rank-2
system `T` there is a surjective homomorphism `W(S) →* W(T)` sending generators to generators,
and its kernel consists of the powers of `(s₀ s₁)^N` and of its inverse `(s₁ s₀)^N`, where `N`
is the order of `s₀ s₁` in `W(T)` (`N = 0` if infinite, and then the kernel is trivial). -/
theorem rank2_quotient_of_infinite_order (T : ReflectionSystem 2) (hS : S.rotationOrder = 0) :
    ∃ φ : S.W_group →* T.W_group, Function.Surjective φ ∧
      (∀ i, φ (S.generator i) = T.generator i) ∧
      ∀ x, φ x = 1 ↔ ∃ k : ℕ, x = (S.generator 0 * S.generator 1) ^ (T.rotationOrder * k) ∨
        x = (S.generator 1 * S.generator 0) ^ (T.rotationOrder * k) := by
  obtain ⟨e, he0, he1⟩ : ∃ e : DihedralGroup 0 ≃* S.W_group,
      e (.sr 0) = S.generator 0 ∧ e (.sr 1) = S.generator 1 := by
    have h0 := S.rank2MulEquivDihedral_sr_zero
    have h1 := S.rank2MulEquivDihedral_sr_one
    generalize S.rank2MulEquivDihedral = e at h0 h1
    revert e
    rw [hS]
    exact fun e h0 h1 => ⟨e, h0, h1⟩
  have hr : e (.r 1) = S.generator 0 * S.generator 1 := by
    rw [← he0, ← he1, ← map_mul, DihedralGroup.sr_mul_sr, sub_zero]
  have hr' : e (.r (-1)) = S.generator 1 * S.generator 0 := by
    rw [← he0, ← he1, ← map_mul, DihedralGroup.sr_mul_sr, zero_sub]
  set N := T.rotationOrder with hN
  refine ⟨(T.rank2MulEquivDihedral.toMonoidHom.comp (dihedralReduce N)).comp
    e.symm.toMonoidHom, ?_, ?_, ?_⟩
  · refine (T.rank2MulEquivDihedral.surjective.comp ?_).comp e.symm.surjective
    rintro (i | i) <;> obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    · exact ⟨.r k, rfl⟩
    · exact ⟨.sr k, rfl⟩
  · intro i
    fin_cases i
    · change T.rank2MulEquivDihedral (dihedralReduce N (e.symm (S.generator 0))) = T.generator 0
      rw [← he0, e.symm_apply_apply, ← rank2MulEquivDihedral_sr_zero]
      exact congrArg (fun z => T.rank2MulEquivDihedral (.sr z)) Int.cast_zero
    · change T.rank2MulEquivDihedral (dihedralReduce N (e.symm (S.generator 1))) = T.generator 1
      rw [← he1, e.symm_apply_apply, ← rank2MulEquivDihedral_sr_one]
      exact congrArg (fun z => T.rank2MulEquivDihedral (.sr z)) Int.cast_one
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change T.rank2MulEquivDihedral (dihedralReduce N (e.symm (e y))) = 1 ↔ _
    rw [e.symm_apply_apply, EmbeddingLike.map_eq_one_iff, ← hr, ← hr']
    simp only [← map_pow, e.injective.eq_iff, DihedralGroup.r_pow]
    rcases y with i | i
    · change (DihedralGroup.r (@Int.cast (ZMod N) _ i) = 1) ↔ _
      rw [DihedralGroup.one_def, DihedralGroup.r.injEq]
      refine Iff.trans (ZMod.intCast_zmod_eq_zero_iff_dvd (show ℤ from i) N) ?_
      simp only [DihedralGroup.r.injEq]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨n, rfl | rfl⟩ := c.eq_nat_or_neg
        · refine ⟨n, Or.inl (hc.trans ?_)⟩
          rw [one_mul]
          exact (Int.natCast_mul N n).symm
        · refine ⟨n, Or.inr (hc.trans ?_)⟩
          rw [neg_one_mul, mul_neg]
          exact congrArg Neg.neg (Int.natCast_mul N n).symm
      · rintro ⟨n, h | h⟩
        · refine ⟨n, h.trans ?_⟩
          rw [one_mul]
          exact Int.natCast_mul N n
        · refine ⟨-n, h.trans ?_⟩
          rw [neg_one_mul, mul_neg]
          exact congrArg Neg.neg (Int.natCast_mul N n)
    · constructor
      · intro h
        rw [DihedralGroup.one_def] at h
        exact absurd h (by
          change DihedralGroup.sr (@Int.cast (ZMod N) _ i) ≠ DihedralGroup.r 0
          exact nofun)
      · rintro ⟨n, h | h⟩ <;> cases h

end ReflectionSystem

namespace MixedSignCoxeter

open ReflectionSystem RootPositivity

section RankTwoGroups

/-- In the classical group `W(+, +)[m]`, `s₀ s₁` has order exactly `m`
(`0`, meaning infinite, for `m = ∞`). -/
theorem orderOf_rank2_classical (m : Option ℕ) (hm : ∀ k, m = some k → 2 ≤ k) :
    (rank2Graph Sign.pos Sign.pos m hm).toReflectionSystem.rotationOrder = m.getD 0 := by
  set Γ := rank2Graph Sign.pos Sign.pos m hm with hΓ
  have hcl : Γ.IsClassical := fun i => by simp [hΓ, rank2Graph]
  have hS := isCoxeterForm_of_isClassical hcl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hB : Γ.toReflectionSystem.B 0 1 = edgeEntry m := by
    simp [hΓ, MixedSignCoxeterGraph.toReflectionSystem, MixedSignCoxeterGraph.toBilinearForm,
      rank2Graph]
  rcases m with _ | m
  · rw [Option.getD_none, rotationOrder, orderOf_eq_zero_iff']
    intro k hk
    refine prop_3_11_infinite_order _ h01 ((hS.1 0).trans (hS.1 1).symm) ?_ k hk
    rw [hS.1 0, hB, edgeEntry_none]
    norm_num
  · have hm2 : 2 ≤ m := hm m rfl
    rw [Option.getD_some, rotationOrder]
    refine Nat.dvd_antisymm ?_ ?_
    · have h := wordProd_altList_two_mul hS h01 hm2 hB
      rw [wordProd_altList, altWord_even] at h
      exact orderOf_dvd_of_pow_eq_one h
    · -- `(s₀ s₁)^k = 1` forces `cos (2 k π / m) = 1`
      set k := orderOf (reflectionMatrix Γ.toReflectionSystem.B 0 *
        reflectionMatrix Γ.toReflectionSystem.B 1) with hk
      have hc : -2 * Γ.toReflectionSystem.B 0 1 / Γ.toReflectionSystem.B 0 0 =
          2 * Real.cos (Real.pi / m) := by
        rw [hS.1 0, hB]; simp only [edgeEntry]; ring
      have hroot := alternating_word_root Γ.toReflectionSystem h01 _ hc
        ((coeff_symm hS 0 1).trans hc) (2 * k)
      rw [altWord_even, hk, pow_orderOf_eq_one, ← hk, Matrix.one_mulVec] at hroot
      simp only [Nat.mul_mod_right, ↓reduceIte] at hroot
      have e0 : chebSeq (2 * Real.cos (Real.pi / m)) (2 * k + 1) = 1 := by
        simpa [pairVec] using (congrFun hroot 0).symm
      have e1 : chebSeq (2 * Real.cos (Real.pi / m)) (2 * k) = 0 := by
        simpa [pairVec] using (congrFun hroot 1).symm
      have s0 := chebSeq_mul_sin (Real.pi / m) (2 * k + 1)
      have s1 := chebSeq_mul_sin (Real.pi / m) (2 * k)
      rw [e0, one_mul] at s0
      rw [e1, zero_mul] at s1
      have hcast : ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / m) =
          ((2 * k : ℕ) : ℝ) * (Real.pi / m) + Real.pi / m := by push_cast; ring
      rw [hcast, Real.sin_add, ← s1, zero_mul, zero_add] at s0
      have hcos : Real.cos (((2 * k : ℕ) : ℝ) * (Real.pi / m)) = 1 :=
        mul_right_cancel₀ (sin_pi_div_pos hm2).ne' (by rw [one_mul]; exact s0.symm)
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hkn : (k : ℝ) = n * m := by
        have hpi := Real.pi_ne_zero
        field_simp at hn
        push_cast at hn
        linarith
      exact Int.natCast_dvd_natCast.mp ⟨n, by rw [mul_comm]; exact_mod_cast hkn⟩

/-- In the mixed group `W(+, -)[m]` with `m ≠ 2` (so `3 ≤ m ≤ ∞`), `s₀ s₁` has infinite
order. -/
theorem orderOf_rank2_mixed (m : Option ℕ) (hm : ∀ k, m = some k → 2 ≤ k) (h2 : m ≠ some 2) :
    (rank2Graph Sign.pos Sign.neg m hm).toReflectionSystem.rotationOrder = 0 := by
  have hc : edgeEntry m ≠ 0 := by
    rcases m with _ | m
    · exact edgeEntry_none_ne_zero
    · refine edgeEntry_ne_zero_of_three_le ?_
      have := hm m rfl
      have : m ≠ 2 := fun h => h2 (by rw [h])
      omega
  rw [rotationOrder, orderOf_eq_zero_iff']
  intro k hk
  obtain ⟨h0, h1⟩ := rank2_pm_generators m hm
  change (reflectionMatrix (rank2Graph Sign.pos Sign.neg m hm).toBilinearForm 0 *
    reflectionMatrix (rank2Graph Sign.pos Sign.neg m hm).toBilinearForm 1) ^ k ≠ 1
  rw [h0, h1]
  exact rank2_pm_infinite_order _ hc k hk

/-- **The classical rank-2 group is a quotient of the mixed one.** For `3 ≤ m < ∞`, sending
generators to generators is a surjective homomorphism `φ : W(+, -)[m] →* W(+, +)[m]`, and
`φ x = 1` exactly when `x` is an integer power of `(s₀ s₁)^m` (the powers of the inverse are
written with `s₁ s₀ = (s₀ s₁)⁻¹`). So the minus sign removes the relation `(s₀ s₁)^m = 1`. -/
theorem rank2_mixed_to_classical_quotient (m : ℕ) (h3 : 3 ≤ m)
    (hm : ∀ k, some m = some k → 2 ≤ k) :
    let S := (rank2Graph Sign.pos Sign.neg (some m) hm).toReflectionSystem
    let T := (rank2Graph Sign.pos Sign.pos (some m) hm).toReflectionSystem
    ∃ φ : S.W_group →* T.W_group, Function.Surjective φ ∧
      (∀ i, φ (S.generator i) = T.generator i) ∧
      ∀ x, φ x = 1 ↔ ∃ k : ℕ, x = (S.generator 0 * S.generator 1) ^ (m * k) ∨
        x = (S.generator 1 * S.generator 0) ^ (m * k) := by
  intro S T
  have hT : T.rotationOrder = m := orderOf_rank2_classical (some m) hm
  have h := S.rank2_quotient_of_infinite_order T
    (orderOf_rank2_mixed (some m) hm (by simp; omega))
  rwa [hT] at h

/-- **At `m = ∞` the two groups are isomorphic**, by an isomorphism sending generators to
generators: the classical group has no relation `(s₀ s₁)^m = 1` to lose. The isomorphism is
one of abstract groups only. -/
theorem rank2_inf_mixed_equiv_classical (hm : ∀ k, (none : Option ℕ) = some k → 2 ≤ k) :
    let S := (rank2Graph Sign.pos Sign.neg none hm).toReflectionSystem
    let T := (rank2Graph Sign.pos Sign.pos none hm).toReflectionSystem
    ∃ φ : S.W_group ≃* T.W_group, ∀ i, φ (S.generator i) = T.generator i := by
  intro S T
  have hT : T.rotationOrder = 0 := orderOf_rank2_classical none hm
  obtain ⟨φ, hsurj, hgen, hker⟩ := S.rank2_quotient_of_infinite_order T
    (orderOf_rank2_mixed none hm (by simp))
  have hone : ∀ x, φ x = 1 → x = 1 := by
    intro x hx
    obtain ⟨k, h | h⟩ := (hker x).mp hx <;> simpa [hT] using h
  refine ⟨MulEquiv.ofBijective φ ⟨fun x y hxy => ?_, hsurj⟩, hgen⟩
  -- `W(S)` is a submonoid closed under inverses
  obtain ⟨v, hv, hyv, hvy⟩ := W_group_has_inv S y.2
  have h1 : φ (x * ⟨v, hv⟩) = 1 := by
    rw [map_mul, hxy, ← map_mul, show y * ⟨v, hv⟩ = 1 from Subtype.ext hyv, map_one]
  have h2 : (⟨v, hv⟩ : S.W_group) * y = 1 := Subtype.ext hvy
  calc x = x * (⟨v, hv⟩ * y) := by rw [h2, mul_one]
    _ = y := by rw [← mul_assoc, hone _ h1, one_mul]

/-- In the classical affine group `W(+, +)[∞]` every element has trace `2` (the powers of
`s₀ s₁`) or `0` (the reflections). -/
theorem rank2_inf_classical_trace (hm : ∀ k, (none : Option ℕ) = some k → 2 ≤ k)
    {w : Matrix (Fin 2) (Fin 2) ℝ}
    (hw : w ∈ (rank2Graph Sign.pos Sign.pos none hm).toReflectionSystem.W_group) :
    w.trace = 2 ∨ w.trace = 0 := by
  suffices h : (∃ t : ℝ, w = !![1 + t, -t; t, 1 - t]) ∨ ∃ t : ℝ, w = !![t - 1, 2 - t; t, 1 - t] by
    rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · left; rw [Matrix.trace_fin_two_of]; ring
    · right; rw [Matrix.trace_fin_two_of]; ring
  induction hw using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    right
    fin_cases i
    · refine ⟨0, ?_⟩
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [reflectionMatrix_apply, MixedSignCoxeterGraph.toReflectionSystem,
          MixedSignCoxeterGraph.toBilinearForm, rank2Graph, Sign.toReal, edgeEntry]
    · refine ⟨2, ?_⟩
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [reflectionMatrix_apply, MixedSignCoxeterGraph.toReflectionSystem,
          MixedSignCoxeterGraph.toBilinearForm, rank2Graph, Sign.toReal, edgeEntry]
  | one => exact Or.inl ⟨0, by simp [Matrix.one_fin_two]⟩
  | mul x y _ _ hx hy =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · refine Or.inl ⟨a + b, ?_⟩
      rw [Matrix.mul_fin_two]; congr! 3 <;> ring_nf
    · refine Or.inr ⟨b - a, ?_⟩
      rw [Matrix.mul_fin_two]; congr! 3 <;> ring_nf
    · refine Or.inr ⟨a + b, ?_⟩
      rw [Matrix.mul_fin_two]; congr! 3 <;> ring_nf
    · refine Or.inl ⟨b - a, ?_⟩
      rw [Matrix.mul_fin_two]; congr! 3 <;> ring_nf

/-- **At `m = ∞` the two groups are not conjugate**: no invertible matrix `P` (orthogonal or
not) satisfies `P W(+, -)[∞] P⁻¹ = W(+, +)[∞]`. Already `P (s₀ s₁) P⁻¹` is outside
`W(+, +)[∞]`: it has trace `-6`, and `rank2_inf_classical_trace` allows only `2` and `0`. So
the isomorphism of `rank2_inf_mixed_equiv_classical` does not come from a change of basis. -/
theorem rank2_inf_mixed_not_conjugate_classical
    (hm : ∀ k, (none : Option ℕ) = some k → 2 ≤ k) (P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    let S := (rank2Graph Sign.pos Sign.neg none hm).toReflectionSystem
    let T := (rank2Graph Sign.pos Sign.pos none hm).toReflectionSystem
    P.val * (reflectionMatrix S.B 0 * reflectionMatrix S.B 1) * P⁻¹.val ∉ T.W_group ∧
      ¬ ∀ w, w ∈ S.W_group ↔ P.val * w * P⁻¹.val ∈ T.W_group := by
  intro S T
  have hout : P.val * (reflectionMatrix S.B 0 * reflectionMatrix S.B 1) * P⁻¹.val ∉
      T.W_group := by
    intro hmem
    have htr : (reflectionMatrix S.B 0 * reflectionMatrix S.B 1).trace = -6 := by
      obtain ⟨h0, h1⟩ := rank2_pm_generators none hm
      change (reflectionMatrix (rank2Graph Sign.pos Sign.neg none hm).toBilinearForm 0 *
        reflectionMatrix (rank2Graph Sign.pos Sign.neg none hm).toBilinearForm 1).trace = -6
      rw [h0, h1, edgeEntry_none, s0PM, s1PM, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
      norm_num
    have h := rank2_inf_classical_trace hm hmem
    rw [Matrix.trace_units_conj, htr] at h
    norm_num at h
  exact ⟨hout, fun h => hout ((h _).mp
    (mul_mem (Submonoid.subset_closure ⟨0, rfl⟩) (Submonoid.subset_closure ⟨1, rfl⟩)))⟩

end RankTwoGroups

end MixedSignCoxeter
