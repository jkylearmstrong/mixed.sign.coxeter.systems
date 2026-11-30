/-
Copyright (c) 2026 Johnathon Kyle Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixedSignCoxeter.SpectralClassification
public import MixedSignCoxeter.AlternatingSquare
public import MixedSignCoxeter.RemarksAndClassical

@[expose] public section

/-!
# Spectra of principal elements (Theorem 3.34, Question 3.35, Remark 3.30)

`SpectralRadius.lean`, `AlternatingSquare.lean` and `RemarksAndClassical.lean` prove that
hand-written integer matrices are annihilated by explicit polynomials, and they locate roots of
those polynomials. A root of an annihilating polynomial need not be an eigenvalue, and the
matrices were never tied to the graphs. This file closes both gaps.

* The hand-written generators are the generating reflections `reflectionMatrix B(Γ) i` of
  explicit mixed-sign graphs (`example333Graph_reflectionMatrix`,
  `altSquareGraph_reflectionMatrix`, `A2pmGraph_reflectionMatrix`, `A3Graph_reflectionMatrix`,
  `A4Graph_reflectionMatrix`, `A5Graph_reflectionMatrix`).
* Large eigenvalues are exhibited with explicit eigenvectors: a column of the adjugate of
  `λ - w`, whose entries are polynomials in `λ`.
* Upper bounds hold for every complex eigenvalue: an eigenvalue is a root of the annihilating
  polynomial. Roots of the palindromic polynomials are bounded through `y = z + 1/z`.

## Main results
* `theorem_3_34_eigenvalues`, `theorem_3_34_spectralRadius` (**Theorem 3.34 / Theorem 1.7**):
  in Example 3.33, `ρ(w_lin) ≤ 3.7 < 5.5 ≤ ρ(w_bp)`.
* `question_3_35_spectralRadius` (**Question 3.35**): on `C₄(+,-,+,-)`,
  `ρ(w_circ) < 4 < 5.8 ≤ ρ(w_bp)`.
* `remark_3_30_oscillation` (**Remark 3.30**): `ρ(A₂(+,-)) > 2.6`, `ρ(A₃(-,+,+)) = 1`,
  `ρ(A₄(-,+,+,+)) > 2.15` and `ρ(A₅(-,+,+,+,+)) ≤ 2.13`.

Here `ρ` is `ReflectionSystem.spectralRadius` (Definition 2.61).
-/

open Matrix

namespace MixedSignCoxeter

section General

variable {n : ℕ}

/-- If `W v = μ v` then `W^k v = μ^k v`. -/
lemma pow_mulVec_of_mulVec_eq_smul {W : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {v : Fin n → ℂ}
    (h : W *ᵥ v = μ • v) (k : ℕ) : (W ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- A nonzero vector has a nonzero coordinate. -/
lemma exists_ne_zero_coord {v : Fin n → ℂ} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext h)

/-- The complexification of an integer matrix. -/
lemma map_intCast_map_ofReal (Z : Matrix (Fin n) (Fin n) ℤ) :
    ((Z.map (Int.cast : ℤ → ℝ)).map (↑) : Matrix (Fin n) (Fin n) ℂ) =
      Z.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp

/-- If `y` is a root of `y² + b y + c` with negative discriminant, then `‖y‖² = c`. -/
lemma norm_sq_of_quadratic_root {b c : ℝ} (hdisc : b ^ 2 < 4 * c) {y : ℂ}
    (hy : y ^ 2 + b * y + c = 0) : ‖y‖ ^ 2 = c := by
  have hre := congrArg Complex.re hy
  have him := congrArg Complex.im hy
  simp [sq] at hre him
  rw [Complex.sq_norm, Complex.normSq_apply]
  have ht : y.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg (2 * y.re + b)]
  have ha : 2 * y.re + b = 0 := by
    have : y.im * (2 * y.re + b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ht
    · exact h
  linear_combination -hre + y.re * ha

/-- For `z` a root of `z² - y z + 1 = 0` we have `‖z‖² ≤ ‖y‖ ‖z‖ + 1`. -/
lemma norm_sq_le_of_palindromic {y z : ℂ} (h : z ^ 2 = y * z - 1) :
    ‖z‖ ^ 2 ≤ ‖y‖ * ‖z‖ + 1 := by
  calc ‖z‖ ^ 2 = ‖y * z - 1‖ := by rw [← norm_pow, h]
    _ ≤ ‖y * z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖y‖ * ‖z‖ + 1 := by simp

end General

/-! ### Generic graph builder -/

/-- A simply-laced mixed-sign graph: weight `3` on the edges of `adj`, weight `2` otherwise. -/
def simplyLacedGraph {n : ℕ} (sign : Fin n → Sign) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ i j, adj i j = adj j i) : MixedSignCoxeterGraph n where
  sign := sign
  weight i j := if adj i j then some 3 else some 2
  weight_symm i j := by rw [hadj]
  weight_ge_two i j m h := by split_ifs at h <;> cases h <;> omega

lemma simplyLacedGraph_bilinearForm_apply {n : ℕ} (sign : Fin n → Sign)
    (adj : Fin n → Fin n → Bool) (hadj : ∀ i j, adj i j = adj j i) (i j : Fin n) :
    (simplyLacedGraph sign adj hadj).toBilinearForm i j =
      if i = j then 2 * (sign i).toReal else if adj i j then -1 else 0 := by
  simp only [MixedSignCoxeterGraph.toBilinearForm, simplyLacedGraph, Matrix.of_apply]
  split_ifs <;> simp [edgeEntry, Real.cos_pi_div_three, Real.cos_pi_div_two]


/-- If each generating reflection of `Γ` is the cast of an integer matrix `gen i`, then so is
every word in them. -/
lemma wordProd_eq_map_intCast {n : ℕ} (Γ : MixedSignCoxeterGraph n)
    (gen : Fin n → Matrix (Fin n) (Fin n) ℤ)
    (hgen : ∀ i, ReflectionSystem.reflectionMatrix Γ.toBilinearForm i =
      (gen i).map (Int.cast : ℤ → ℝ))
    (w : List (Fin n)) :
    Γ.toReflectionSystem.wordProd w = (w.map gen).prod.map (Int.cast : ℤ → ℝ) := by
  induction w with
  | nil => ext r c; simp [ReflectionSystem.wordProd, Matrix.one_apply]
  | cons a t ih =>
    have ih' : (t.map (ReflectionSystem.reflectionMatrix Γ.toReflectionSystem.B)).prod =
        (t.map gen).prod.map (Int.cast : ℤ → ℝ) := ih
    simp only [ReflectionSystem.wordProd, List.map_cons, List.prod_cons] at ih' ⊢
    rw [ih']
    change ReflectionSystem.reflectionMatrix Γ.toBilinearForm a * _ = _
    rw [hgen]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm

/-! ### Theorem 3.34 / Theorem 1.7: Example 3.33 -/

section Example333

/-- Edges `(0,1), (0,2), (2,3), (1,3), (1,5), (3,4), (4,5)` of Example 3.33. -/
def ex333Adj (i j : Fin 6) : Bool :=
  decide ((i.val, j.val) ∈ [(0, 1), (0, 2), (2, 3), (1, 3), (1, 5), (3, 4), (4, 5)] ∨
    (j.val, i.val) ∈ [(0, 1), (0, 2), (2, 3), (1, 3), (1, 5), (3, 4), (4, 5)])

/-- **Example 3.33**: the 6-node bipartite mixed-sign graph with signs `+ + + - + -`. -/
def example333Graph : MixedSignCoxeterGraph 6 :=
  simplyLacedGraph (fun i => if i = 3 ∨ i = 5 then Sign.neg else Sign.pos) ex333Adj
    (by decide)

/-- The integer matrices `sEx333Z` are the generating reflections of `example333Graph`. -/
theorem example333Graph_reflectionMatrix (i : Fin 6) :
    ReflectionSystem.reflectionMatrix example333Graph.toBilinearForm i =
      (sEx333Z i).map (Int.cast : ℤ → ℝ) := by
  ext r c
  simp only [ReflectionSystem.reflectionMatrix_apply, example333Graph,
    simplyLacedGraph_bilinearForm_apply, Matrix.map_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [ex333Adj, sEx333Z, Sign.toReal] <;> norm_num


/-- The product of the reflections along a word equals the cast of the integer product. -/
lemma wordProd_ex333 (w : List (Fin 6)) :
    example333Graph.toReflectionSystem.wordProd w =
      (w.map sEx333Z).prod.map (Int.cast : ℤ → ℝ) :=
  wordProd_eq_map_intCast _ _ example333Graph_reflectionMatrix w

/-- The linear principal element `w_lin = s₀ s₁ s₂ s₃ s₄ s₅` of Example 3.33. -/
noncomputable def wLinEx333 : Matrix (Fin 6) (Fin 6) ℝ :=
  example333Graph.toReflectionSystem.wordProd [0, 1, 2, 3, 4, 5]

/-- The bipartite principal element `w_bp = s₀ s₃ s₅ s₁ s₂ s₄` of Example 3.33. -/
noncomputable def wBpEx333 : Matrix (Fin 6) (Fin 6) ℝ :=
  example333Graph.toReflectionSystem.wordProd [0, 3, 5, 1, 2, 4]

lemma wLinEx333_eq : wLinEx333 = wLinEx333Z.map (Int.cast : ℤ → ℝ) := by
  rw [wLinEx333, wordProd_ex333]
  simp [wLinEx333Z, mul_assoc]

lemma wBpEx333_eq : wBpEx333 = wBpEx333Z.map (Int.cast : ℤ → ℝ) := by
  rw [wBpEx333, wordProd_ex333]
  simp [wBpEx333Z, mul_assoc]

lemma wBpEx333Z_eq : wBpEx333Z =
    !![1, -1, -1, 2, 0, 1; 1, -1, 0, 1, 0, 1; 1, 0, -1, 1, 0, 0;
       -2, 1, 1, -4, 1, -2; 0, 0, 0, 1, -1, 1; -1, 1, 0, -2, 1, -3] := by
  decide

lemma wLinEx333C_annihilated :
    (wLinEx333Z.map (Int.cast : ℤ → ℂ)) ^ 6 + 8 • (wLinEx333Z.map (Int.cast : ℤ → ℂ)) ^ 5 +
      24 • (wLinEx333Z.map (Int.cast : ℤ → ℂ)) ^ 4 +
      33 • (wLinEx333Z.map (Int.cast : ℤ → ℂ)) ^ 3 +
      24 • (wLinEx333Z.map (Int.cast : ℤ → ℂ)) ^ 2 + 8 • wLinEx333Z.map (Int.cast : ℤ → ℂ) +
      1 = 0 := by
  have h := congrArg (Int.castRingHom ℂ).mapMatrix wLinEx333Z_annihilated
  simpa only [map_add, map_pow, map_nsmul, map_one, map_zero, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] using h

/-- Every complex eigenvalue of `w_lin` is a root of `p_lin`. -/
theorem wLinEx333_eigen_root {μ : ℂ} (h : HasEigenC wLinEx333 μ) :
    μ ^ 6 + 8 * μ ^ 5 + 24 * μ ^ 4 + 33 * μ ^ 3 + 24 * μ ^ 2 + 8 * μ + 1 = 0 := by
  obtain ⟨v, hv, heig⟩ := h
  rw [wLinEx333_eq, map_intCast_map_ofReal] at heig
  obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
  have key := congrArg (fun A => (A *ᵥ v) i) wLinEx333C_annihilated
  simp only [add_mulVec, smul_mulVec, pow_mulVec_of_mulVec_eq_smul heig, one_mulVec,
    zero_mulVec, heig] at key
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at key
  simp only [smul_eq_mul, nsmul_eq_mul] at key
  have : (μ ^ 6 + 8 * μ ^ 5 + 24 * μ ^ 4 + 33 * μ ^ 3 + 24 * μ ^ 2 + 8 * μ + 1) * v i = 0 := by
    linear_combination key
  exact (mul_eq_zero.mp this).resolve_right hi

/-- The real root of `y³ + 8y² + 21y + 17` (the palindromic reduction of `p_lin`). -/
lemma qLin_real_root : ∃ r : ℝ, r ∈ Set.Icc (-1.54 : ℝ) (-1.53) ∧
    r ^ 3 + 8 * r ^ 2 + 21 * r + 17 = 0 := by
  have hcont : ContinuousOn (fun y : ℝ => y ^ 3 + 8 * y ^ 2 + 21 * y + 17)
      (Set.Icc (-1.54 : ℝ) (-1.53)) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc ((-1.54 : ℝ) ^ 3 + 8 * (-1.54) ^ 2 + 21 * (-1.54) + 17)
      ((-1.53 : ℝ) ^ 3 + 8 * (-1.53) ^ 2 + 21 * (-1.53) + 17) := by norm_num
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  exact ⟨r, hr, hr0⟩

/-- Every complex eigenvalue of `w_lin` has modulus `< 3.7` (in fact `ρ(w_lin) ≈ 3.0513`). -/
theorem wLinEx333_eigen_norm_lt {μ : ℂ} (h : HasEigenC wLinEx333 μ) : ‖μ‖ < 3.7 := by
  have hp := wLinEx333_eigen_root h
  have hμ0 : μ ≠ 0 := by rintro rfl; norm_num at hp
  set y : ℂ := μ + μ⁻¹ with hy_def
  have hq : y ^ 3 + 8 * y ^ 2 + 21 * y + 17 = 0 := by
    have : μ ^ 3 * (y ^ 3 + 8 * y ^ 2 + 21 * y + 17) =
        μ ^ 6 + 8 * μ ^ 5 + 24 * μ ^ 4 + 33 * μ ^ 3 + 24 * μ ^ 2 + 8 * μ + 1 := by
      rw [hy_def]; field_simp; ring
    rw [hp] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hμ0)
  have hz : μ ^ 2 = y * μ - 1 := by rw [hy_def]; field_simp; ring
  have hbound := norm_sq_le_of_palindromic hz
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := qLin_real_root
  have hrC : (r : ℂ) ^ 3 + 8 * (r : ℂ) ^ 2 + 21 * (r : ℂ) + 17 = 0 := by exact_mod_cast hr
  have hfac : (y - r) * (y ^ 2 + ((8 + r : ℝ) : ℂ) * y + ((21 + 8 * r + r ^ 2 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination hq - hrC
  have hy : ‖y‖ ≤ 3.34 := by
    rcases mul_eq_zero.mp hfac with h1 | h1
    · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · have hsq := norm_sq_of_quadratic_root (by nlinarith) h1
      nlinarith [norm_nonneg y]
  by_contra hge
  push Not at hge
  nlinarith [norm_nonneg y, norm_nonneg μ]

/-- `p_bp` has a real root in `[-5.6, -5.5]`. -/
lemma pBp_root_near : ∃ lam : ℝ, lam ∈ Set.Icc (-5.6 : ℝ) (-5.5) ∧
    lam ^ 6 + 9 * lam ^ 5 + 24 * lam ^ 4 + 31 * lam ^ 3 + 24 * lam ^ 2 + 9 * lam + 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ =>
      x ^ 6 + 9 * x ^ 5 + 24 * x ^ 4 + 31 * x ^ 3 + 24 * x ^ 2 + 9 * x + 1)
      (Set.Icc (-5.6 : ℝ) (-5.5)) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc
      ((-5.5 : ℝ) ^ 6 + 9 * (-5.5) ^ 5 + 24 * (-5.5) ^ 4 + 31 * (-5.5) ^ 3 + 24 * (-5.5) ^ 2 +
        9 * (-5.5) + 1)
      ((-5.6 : ℝ) ^ 6 + 9 * (-5.6) ^ 5 + 24 * (-5.6) ^ 4 + 31 * (-5.6) ^ 3 + 24 * (-5.6) ^ 2 +
        9 * (-5.6) + 1) := by norm_num
  obtain ⟨lam, hlam, h0⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  exact ⟨lam, hlam, h0⟩

/-- `w_bp` has a real eigenvalue `λ_bp ∈ [-5.6, -5.5]`, with an explicit eigenvector
(a column of the adjugate of `λ - w_bp`). -/
theorem wBpEx333_real_eigenvalue : ∃ lam : ℝ, lam ∈ Set.Icc (-5.6 : ℝ) (-5.5) ∧
    HasEigenC wBpEx333 lam := by
  obtain ⟨x, ⟨hx1, hx2⟩, hp⟩ := pBp_root_near
  refine ⟨x, ⟨hx1, hx2⟩, ?_⟩
  let v : Fin 6 → ℝ := ![-x ^ 4 - 7 * x ^ 3 - 12 * x ^ 2 - 7 * x - 1, -2 * x ^ 2 - 2 * x,
    x ^ 5 + 8 * x ^ 4 + 16 * x ^ 3 + 14 * x ^ 2 + 7 * x + 1,
    x ^ 4 + 6 * x ^ 3 + 9 * x ^ 2 + 6 * x + 1, x ^ 3 + 4 * x ^ 2 + 4 * x + 1, -x ^ 3 - x ^ 2 - x]
  have hv : v ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 1
    simp [v] at h1
    nlinarith
  refine hasEigenC_of_real hv ?_
  rw [wBpEx333_eq, wBpEx333Z_eq]
  funext i
  fin_cases i <;>
    simp [v, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    first
    | ring1
    | linear_combination hp
    | linear_combination (-1 : ℝ) * hp

/-- **Theorem 3.34 / Theorem 1.7 (eigenvalue form)**: in Example 3.33 the bipartite principal
element `w_bp` has a real eigenvalue `λ_bp ∈ [-5.6, -5.5]`, while every complex eigenvalue of the
linear principal element `w_lin` has modulus `< 3.7`. Both matrices are the products of the
generating reflections of `example333Graph`. -/
theorem theorem_3_34_eigenvalues :
    (∃ lam : ℝ, lam ∈ Set.Icc (-5.6 : ℝ) (-5.5) ∧ HasEigenC wBpEx333 lam) ∧
      ∀ μ : ℂ, HasEigenC wLinEx333 μ → ‖μ‖ < 3.7 :=
  ⟨wBpEx333_real_eigenvalue, fun _ h => wLinEx333_eigen_norm_lt h⟩

/-- **Theorem 3.34 / Theorem 1.7 (spectral radius form)**: `ρ(w_lin) ≤ 3.7 < 5.5 ≤ ρ(w_bp)`,
so the bipartite principal element does not minimize the spectral radius. -/
theorem theorem_3_34_spectralRadius :
    ReflectionSystem.spectralRadius wLinEx333 ≤ 3.7 ∧
      5.5 ≤ ReflectionSystem.spectralRadius wBpEx333 ∧
      ReflectionSystem.spectralRadius wLinEx333 < ReflectionSystem.spectralRadius wBpEx333 := by
  have h1 : ReflectionSystem.spectralRadius wLinEx333 ≤ 3.7 :=
    ReflectionSystem.spectralRadius_le_of_forall _ (by norm_num) fun _ h => (wLinEx333_eigen_norm_lt h).le
  obtain ⟨lam, ⟨_, hl2⟩, hlam⟩ := wBpEx333_real_eigenvalue
  have h2 : 5.5 ≤ ReflectionSystem.spectralRadius wBpEx333 := by
    refine le_trans ?_ (ReflectionSystem.norm_le_spectralRadius _ hlam)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  exact ⟨h1, h2, by linarith⟩

end Example333

/-! ### Question 3.35: the alternating square `C₄(+,-,+,-)` -/

section AlternatingSquareSpectra

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
def c4Adj (i j : Fin 4) : Bool := decide ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val)

/-- The alternating square `C₄(+,-,+,-)` as a mixed-sign graph. -/
def altSquareGraph : MixedSignCoxeterGraph 4 :=
  simplyLacedGraph (fun i => if i = 1 ∨ i = 3 then Sign.neg else Sign.pos) c4Adj (by decide)

/-- The generators `s₀, …, s₃` of `AlternatingSquare.lean`, indexed by node. -/
def altSqGen : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => s0_altSq
  | 1 => s1_altSq
  | 2 => s2_altSq
  | 3 => s3_altSq

/-- `s0_altSq, …, s3_altSq` are the generating reflections of `C₄(+,-,+,-)`. -/
theorem altSquareGraph_reflectionMatrix (i : Fin 4) :
    ReflectionSystem.reflectionMatrix altSquareGraph.toBilinearForm i = altSqGen i := by
  ext r c
  simp only [ReflectionSystem.reflectionMatrix_apply, altSquareGraph,
    simplyLacedGraph_bilinearForm_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [c4Adj, altSqGen, s0_altSq, s1_altSq, s2_altSq, s3_altSq, Sign.toReal] <;> norm_num

lemma altSquare_wordProd (a b c d : Fin 4) :
    altSquareGraph.toReflectionSystem.wordProd [a, b, c, d] =
      altSqGen a * altSqGen b * altSqGen c * altSqGen d := by
  change ReflectionSystem.reflectionMatrix altSquareGraph.toBilinearForm a *
    (ReflectionSystem.reflectionMatrix altSquareGraph.toBilinearForm b *
      (ReflectionSystem.reflectionMatrix altSquareGraph.toBilinearForm c *
        (ReflectionSystem.reflectionMatrix altSquareGraph.toBilinearForm d * 1))) = _
  simp only [altSquareGraph_reflectionMatrix, mul_one, mul_assoc]

/-- `w_altSq_bp` is the bipartite principal element `s₀ s₂ s₁ s₃` of `C₄(+,-,+,-)`. -/
theorem w_altSq_bp_eq_wordProd :
    altSquareGraph.toReflectionSystem.wordProd [0, 2, 1, 3] = w_altSq_bp := by
  rw [altSquare_wordProd]; rfl

/-- `w_altSq_circ` is the cyclic principal element `s₀ s₁ s₂ s₃` of `C₄(+,-,+,-)`. -/
theorem w_altSq_circ_eq_wordProd :
    altSquareGraph.toReflectionSystem.wordProd [0, 1, 2, 3] = w_altSq_circ := by
  rw [altSquare_wordProd]; rfl

/-- `w_bp` has the real eigenvalue `-3 - 2√2 ≈ -5.83`. -/
theorem w_altSq_bp_eigenvalue : HasEigenC w_altSq_bp (-3 - 2 * Real.sqrt 2 : ℝ) := by
  set x : ℝ := -3 - 2 * Real.sqrt 2 with hx
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : x ^ 2 + 6 * x + 1 = 0 := by rw [hx]; nlinarith
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hxlt : x < -1 := by rw [hx]; linarith
  let v : Fin 4 → ℝ := ![-x ^ 2 - 2 * x - 1, x ^ 3 + 7 * x ^ 2 + 9 * x + 3, -x ^ 2 - 2 * x - 1,
    2 * x + 2]
  have hv : v ≠ 0 := by
    intro h0
    have h3 := congr_fun h0 3
    simp [v] at h3
    linarith
  refine hasEigenC_of_real hv ?_
  rw [w_altSq_bp_eq]
  funext i
  fin_cases i <;>
    simp [v, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    first
    | ring1
    | linear_combination (x + 1) ^ 2 * hq
    | linear_combination (-1 : ℝ) * (x + 1) ^ 2 * hq

lemma w_altSq_circC_annihilated :
    (w_altSq_circ.map (↑) : Matrix (Fin 4) (Fin 4) ℂ) ^ 4 +
      7 • (w_altSq_circ.map (↑) : Matrix (Fin 4) (Fin 4) ℂ) ^ 3 +
      16 • (w_altSq_circ.map (↑) : Matrix (Fin 4) (Fin 4) ℂ) ^ 2 +
      7 • (w_altSq_circ.map (↑) : Matrix (Fin 4) (Fin 4) ℂ) + 1 = 0 := by
  have h := congrArg Complex.ofRealHom.mapMatrix w_altSq_circ_annihilated
  have hc : (⇑Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
  simpa only [map_add, map_pow, map_nsmul, map_one, map_zero, RingHom.mapMatrix_apply,
    hc] using h

/-- Every complex eigenvalue of `w_circ` has modulus `< 3.993` (in fact `ρ(w_circ) ≈ 3.5465`). -/
theorem w_altSq_circ_eigen_norm_lt {μ : ℂ} (h : HasEigenC w_altSq_circ μ) : ‖μ‖ < 3.993 := by
  have hp : μ ^ 4 + 7 * μ ^ 3 + 16 * μ ^ 2 + 7 * μ + 1 = 0 := by
    obtain ⟨v, hv, heig⟩ := h
    obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
    have key := congrArg (fun A => (A *ᵥ v) i) w_altSq_circC_annihilated
    simp only [add_mulVec, smul_mulVec, pow_mulVec_of_mulVec_eq_smul heig, one_mulVec,
      zero_mulVec, heig] at key
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at key
    simp only [smul_eq_mul, nsmul_eq_mul] at key
    have : (μ ^ 4 + 7 * μ ^ 3 + 16 * μ ^ 2 + 7 * μ + 1) * v i = 0 := by
      linear_combination key
    exact (mul_eq_zero.mp this).resolve_right hi
  have hμ0 : μ ≠ 0 := by rintro rfl; norm_num at hp
  set y : ℂ := μ + μ⁻¹ with hy_def
  have hq : y ^ 2 + ((7 : ℝ) : ℂ) * y + ((14 : ℝ) : ℂ) = 0 := by
    have : μ ^ 2 * (y ^ 2 + 7 * y + 14) = μ ^ 4 + 7 * μ ^ 3 + 16 * μ ^ 2 + 7 * μ + 1 := by
      rw [hy_def]; field_simp; ring
    rw [hp] at this
    push_cast
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hμ0)
  have hy2 := norm_sq_of_quadratic_root (by norm_num) hq
  have hz : μ ^ 2 = y * μ - 1 := by rw [hy_def]; field_simp; ring
  have hbound := norm_sq_le_of_palindromic hz
  by_contra hge
  push Not at hge
  have ht1 : 0 ≤ ‖μ‖ ^ 2 - 1 := by nlinarith
  have hsq : (‖μ‖ ^ 2 - 1) ^ 2 ≤ (‖y‖ * ‖μ‖) ^ 2 :=
    pow_le_pow_left₀ ht1 (by linarith) 2
  have h14 : (‖y‖ * ‖μ‖) ^ 2 = 14 * ‖μ‖ ^ 2 := by rw [mul_pow, hy2]
  rw [h14] at hsq
  have hm2 : 3.993 ^ 2 ≤ ‖μ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
  nlinarith

/-- **Question 3.35 (spectral radius form)**: on `C₄(+,-,+,-)`,
`ρ(w_circ) < 4 < 5.8 ≤ ρ(w_bp)`, so the bipartite principal element does not minimize the
spectral radius. Both matrices are products of the generating reflections of
`altSquareGraph` (`w_altSq_bp_eq_wordProd`, `w_altSq_circ_eq_wordProd`). -/
theorem question_3_35_spectralRadius :
    ReflectionSystem.spectralRadius w_altSq_circ < 4 ∧
      5.8 ≤ ReflectionSystem.spectralRadius w_altSq_bp := by
  constructor
  · have := ReflectionSystem.spectralRadius_le_of_forall w_altSq_circ (C := 3.993) (by norm_num)
      fun _ h => (w_altSq_circ_eigen_norm_lt h).le
    linarith
  · refine le_trans ?_ (ReflectionSystem.norm_le_spectralRadius _ w_altSq_bp_eigenvalue)
    have hs : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1.4 : ℝ) = Real.sqrt (1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith

end AlternatingSquareSpectra

/-! ### Remark 3.30: oscillation along `A₂(+,-) ⊂ A₃(-,+,+) ⊂ A₄(-,+,+,+) ⊂ A₅(-,+,+,+,+)` -/

section Remark330Spectra

/-- Path adjacency `0 - 1 - ⋯ - (n-1)`. -/
def pathAdj {n : ℕ} (i j : Fin n) : Bool := decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)

lemma pathAdj_symm {n : ℕ} (i j : Fin n) : pathAdj i j = pathAdj j i := by
  simp only [pathAdj]; congr 1; exact propext or_comm

/-- `A₂(+,-)`. -/
def A2pmGraph : MixedSignCoxeterGraph 2 :=
  simplyLacedGraph (fun i => if i = 1 then Sign.neg else Sign.pos) pathAdj pathAdj_symm

/-- `A_n(-,+,…,+)`: a path whose first node is negative. -/
def AnegFirstGraph (n : ℕ) : MixedSignCoxeterGraph n :=
  simplyLacedGraph (fun i => if i.val = 0 then Sign.neg else Sign.pos) pathAdj pathAdj_symm

theorem A2pmGraph_reflectionMatrix (i : Fin 2) :
    ReflectionSystem.reflectionMatrix A2pmGraph.toBilinearForm i =
      (sA2 i).map (Int.cast : ℤ → ℝ) := by
  ext r c
  simp only [ReflectionSystem.reflectionMatrix_apply, A2pmGraph,
    simplyLacedGraph_bilinearForm_apply, Matrix.map_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [pathAdj, sA2, Sign.toReal] <;> norm_num

theorem A3Graph_reflectionMatrix (i : Fin 3) :
    ReflectionSystem.reflectionMatrix (AnegFirstGraph 3).toBilinearForm i =
      (sA3 i).map (Int.cast : ℤ → ℝ) := by
  ext r c
  simp only [ReflectionSystem.reflectionMatrix_apply, AnegFirstGraph,
    simplyLacedGraph_bilinearForm_apply, Matrix.map_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [pathAdj, sA3, Sign.toReal] <;> norm_num

theorem A4Graph_reflectionMatrix (i : Fin 4) :
    ReflectionSystem.reflectionMatrix (AnegFirstGraph 4).toBilinearForm i =
      (sA4 i).map (Int.cast : ℤ → ℝ) := by
  ext r c
  simp only [ReflectionSystem.reflectionMatrix_apply, AnegFirstGraph,
    simplyLacedGraph_bilinearForm_apply, Matrix.map_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [pathAdj, sA4, Sign.toReal] <;> norm_num

theorem A5Graph_reflectionMatrix (i : Fin 5) :
    ReflectionSystem.reflectionMatrix (AnegFirstGraph 5).toBilinearForm i =
      (sA5 i).map (Int.cast : ℤ → ℝ) := by
  ext r c
  simp only [ReflectionSystem.reflectionMatrix_apply, AnegFirstGraph,
    simplyLacedGraph_bilinearForm_apply, Matrix.map_apply]
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [pathAdj, sA5, Sign.toReal] <;> norm_num

/-- Principal element `s₀ s₁` of `A₂(+,-)`. -/
noncomputable def wA2 : Matrix (Fin 2) (Fin 2) ℝ := A2pmGraph.toReflectionSystem.wordProd [0, 1]
/-- Principal element `s₀ s₁ s₂` of `A₃(-,+,+)`. -/
noncomputable def wA3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (AnegFirstGraph 3).toReflectionSystem.wordProd [0, 1, 2]
/-- Principal element `s₀ s₁ s₂ s₃` of `A₄(-,+,+,+)`. -/
noncomputable def wA4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (AnegFirstGraph 4).toReflectionSystem.wordProd [0, 1, 2, 3]
/-- Principal element `s₀ s₁ s₂ s₃ s₄` of `A₅(-,+,+,+,+)`. -/
noncomputable def wA5 : Matrix (Fin 5) (Fin 5) ℝ :=
  (AnegFirstGraph 5).toReflectionSystem.wordProd [0, 1, 2, 3, 4]

lemma wA2_eq : wA2 = wA2Z.map (Int.cast : ℤ → ℝ) := by
  rw [wA2, wordProd_eq_map_intCast _ _ A2pmGraph_reflectionMatrix]; simp [wA2Z]
lemma wA3_eq : wA3 = wA3Z.map (Int.cast : ℤ → ℝ) := by
  rw [wA3, wordProd_eq_map_intCast _ _ A3Graph_reflectionMatrix]; simp [wA3Z, mul_assoc]
lemma wA4_eq : wA4 = wA4Z.map (Int.cast : ℤ → ℝ) := by
  rw [wA4, wordProd_eq_map_intCast _ _ A4Graph_reflectionMatrix]; simp [wA4Z, mul_assoc]
lemma wA5_eq : wA5 = wA5Z.map (Int.cast : ℤ → ℝ) := by
  rw [wA5, wordProd_eq_map_intCast _ _ A5Graph_reflectionMatrix]; simp [wA5Z, mul_assoc]

lemma wA2Z_eq : wA2Z = !![-2, -1; -1, -1] := by decide
lemma wA3Z_eq : wA3Z = !![-2, 0, 1; 1, 0, -1; 0, 1, -1] := by decide
lemma wA4Z_eq : wA4Z = !![-2, 0, 0, 1; 1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1] := by decide

/-- `A₂(+,-)` has a real eigenvalue `< -2.6`. -/
theorem wA2_real_eigenvalue : ∃ lam : ℝ, lam < -2.6 ∧ HasEigenC wA2 lam := by
  obtain ⟨x, hx, hp⟩ := remark_3_30_A2_root_gt
  refine ⟨x, hx, ?_⟩
  let v : Fin 2 → ℝ := ![-1, x + 2]
  have hv : v ≠ 0 := by
    intro h0; have := congr_fun h0 0; simp [v] at this
  refine hasEigenC_of_real hv ?_
  rw [wA2_eq, wA2Z_eq]
  funext i
  fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_succ]
  first
    | linear_combination hp
    | linear_combination (-1 : ℝ) * hp

/-- `A₄(-,+,+,+)` has a real eigenvalue `< -2.15`. -/
theorem wA4_real_eigenvalue : ∃ lam : ℝ, lam < -2.15 ∧ HasEigenC wA4 lam := by
  obtain ⟨x, hx, hp⟩ := remark_3_30_A4_root_gt
  refine ⟨x, hx, ?_⟩
  let v : Fin 4 → ℝ := ![x ^ 3 + x ^ 2 + x + 1, x ^ 2 + x + 1, x + 1, 1]
  have hv : v ≠ 0 := by
    intro h0; have := congr_fun h0 3; simp [v] at this
  refine hasEigenC_of_real hv ?_
  rw [wA4_eq, wA4Z_eq]
  funext i
  fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    first
    | ring1
    | linear_combination hp
    | linear_combination (-1 : ℝ) * hp

/-- `-1` is an eigenvalue of the principal element of `A₃(-,+,+)`. -/
theorem wA3_eigenvalue_neg_one : HasEigenC wA3 ((-1 : ℝ) : ℂ) := by
  let v : Fin 3 → ℝ := ![1, 0, 1]
  have hv : v ≠ 0 := by
    intro h0; have := congr_fun h0 0; simp [v] at this
  refine hasEigenC_of_real hv ?_
  rw [wA3_eq, wA3Z_eq]
  funext i
  fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_succ]
  norm_num

/-- Every complex eigenvalue of the principal element of `A₃(-,+,+)` is `-1`. -/
theorem wA3_eigen_eq_neg_one {μ : ℂ} (h : HasEigenC wA3 μ) : μ = -1 := by
  obtain ⟨v, hv, heig⟩ := h
  rw [wA3_eq, map_intCast_map_ofReal] at heig
  obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
  have hann : (wA3Z.map (Int.cast : ℤ → ℂ) + 1) ^ 3 = 0 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix wA3Z_annihilated
    simpa only [map_add, map_pow, map_one, map_zero, RingHom.mapMatrix_apply,
      Int.coe_castRingHom] using h
  have heig' : (wA3Z.map (Int.cast : ℤ → ℂ) + 1) *ᵥ v = (μ + 1) • v := by
    rw [add_mulVec, one_mulVec, heig, add_smul, one_smul]
  have key := congrArg (fun A => (A *ᵥ v) i) hann
  simp only [pow_mulVec_of_mulVec_eq_smul heig', zero_mulVec, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at key
  have h3 : (μ + 1) ^ 3 = 0 := (mul_eq_zero.mp key).resolve_right hi
  linear_combination pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h3

/-- Every complex eigenvalue of the principal element of `A₅(-,+,+,+,+)` has modulus `< 2.13`. -/
theorem wA5_eigen_norm_lt {μ : ℂ} (h : HasEigenC wA5 μ) : ‖μ‖ < 2.13 := by
  obtain ⟨v, hv, heig⟩ := h
  rw [wA5_eq, map_intCast_map_ofReal] at heig
  obtain ⟨i, hi⟩ := exists_ne_zero_coord hv
  have hann : (wA5Z.map (Int.cast : ℤ → ℂ)) ^ 5 + 3 • (wA5Z.map (Int.cast : ℤ → ℂ)) ^ 4 +
      3 • (wA5Z.map (Int.cast : ℤ → ℂ)) ^ 3 + 3 • (wA5Z.map (Int.cast : ℤ → ℂ)) ^ 2 +
      3 • wA5Z.map (Int.cast : ℤ → ℂ) + 1 = 0 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix wA5Z_annihilated
    simpa only [map_add, map_pow, map_nsmul, map_one, map_zero, RingHom.mapMatrix_apply,
      Int.coe_castRingHom] using h
  have key := congrArg (fun A => (A *ᵥ v) i) hann
  simp only [add_mulVec, smul_mulVec, pow_mulVec_of_mulVec_eq_smul heig, one_mulVec,
    zero_mulVec, heig] at key
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at key
  simp only [smul_eq_mul, nsmul_eq_mul] at key
  have : (μ ^ 5 + 3 * μ ^ 4 + 3 * μ ^ 3 + 3 * μ ^ 2 + 3 * μ + 1) * v i = 0 := by
    linear_combination key
  exact remark_3_30_A5_roots_lt μ ((mul_eq_zero.mp this).resolve_right hi)

/-- **Remark 3.30 (oscillation of spectral radii)**: along
`A₂(+,-) ⊂ A₃(-,+,+) ⊂ A₄(-,+,+,+) ⊂ A₅(-,+,+,+,+)` the spectral radii of the principal
elements `s₀ s₁ ⋯ s_{n-1}` satisfy
`ρ(A₂) > 2.6 > 1 = ρ(A₃) < 2.15 < ρ(A₄)` and `ρ(A₅) ≤ 2.13 < ρ(A₄)`. -/
theorem remark_3_30_oscillation :
    2.6 < ReflectionSystem.spectralRadius wA2 ∧
      ReflectionSystem.spectralRadius wA3 = 1 ∧
      2.15 < ReflectionSystem.spectralRadius wA4 ∧
      ReflectionSystem.spectralRadius wA5 ≤ 2.13 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hxe⟩ := wA2_real_eigenvalue
    refine lt_of_lt_of_le ?_ (ReflectionSystem.norm_le_spectralRadius _ hxe)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  · refine le_antisymm (ReflectionSystem.spectralRadius_le_of_forall _ (by norm_num) fun μ h => ?_) ?_
    · rw [wA3_eigen_eq_neg_one h]; simp
    · have := ReflectionSystem.norm_le_spectralRadius _ wA3_eigenvalue_neg_one
      simpa using this
  · obtain ⟨x, hx, hxe⟩ := wA4_real_eigenvalue
    refine lt_of_lt_of_le ?_ (ReflectionSystem.norm_le_spectralRadius _ hxe)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  · exact ReflectionSystem.spectralRadius_le_of_forall _ (by norm_num) fun _ h => (wA5_eigen_norm_lt h).le

end Remark330Spectra

end MixedSignCoxeter
