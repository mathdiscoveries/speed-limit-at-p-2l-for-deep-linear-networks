/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Frames
public import SchattenPDeepLinearCriticalExponents.Duality

/-!
# Spectral functions near a matrix with a spectral gap

Tools for Lemma 9 of the written proof: the Frobenius norm and its rules, the reflection in the span
of orthonormal columns, the Lipschitz bound in the Frobenius norm for functions of the singular
values with a Lipschitz profile that vanishes at zero, and the near orthogonality of the small
singular vectors to the reference spaces.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {m n l r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The Frobenius norm. -/
def nF (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := √(frob A A)

theorem nF_eq (A : Matrix (Fin m) (Fin n) ℝ) : nF A = schatten 2 A := (schatten_two A).symm

theorem nF_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ nF A := Real.sqrt_nonneg _

theorem nF_sq (A : Matrix (Fin m) (Fin n) ℝ) : nF A ^ 2 = frob A A := Real.sq_sqrt (frob_self_nonneg A)

theorem nF_add (A B : Matrix (Fin m) (Fin n) ℝ) : nF (A + B) ≤ nF A + nF B := by
  simp only [nF_eq]; exact schatten_add_le ENNReal.one_lt_two A B

theorem nF_sub (A B : Matrix (Fin m) (Fin n) ℝ) : nF (A - B) ≤ nF A + nF B := by
  simp only [nF_eq]; exact schatten_sub_le ENNReal.one_lt_two A B

theorem nF_smul (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : nF (c • A) = |c| * nF A := by
  rw [nF, frob_smul_left, frob_smul_right, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs, nF]

theorem nF_transpose (A : Matrix (Fin m) (Fin n) ℝ) : nF Aᵀ = nF A := by rw [nF, frob_transpose, nF]

theorem nF_sub_comm (A B : Matrix (Fin m) (Fin n) ℝ) : nF (A - B) = nF (B - A) := by
  rw [← neg_sub, ← neg_one_smul ℝ, nF_smul]; simp

theorem nF_zero : nF (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by rw [nF, frob_zero_left, Real.sqrt_zero]

theorem nF_eq_zero {A : Matrix (Fin m) (Fin n) ℝ} : nF A = 0 ↔ A = 0 := by
  rw [nF, Real.sqrt_eq_zero (frob_self_nonneg A), frob_self_eq_zero]

theorem abs_entry_le_nF (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) : |A i j| ≤ nF A := by
  refine Real.abs_le_sqrt ?_
  rw [frob_eq_sum, sq]
  exact (Finset.single_le_sum (f := fun j => A i j * A i j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, A i j * A i j)
      (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem nF_mul (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) : nF (A * B) ≤ nF A * nF B := by
  rw [nF, nF, nF, ← Real.sqrt_mul (frob_self_nonneg A)]
  refine Real.sqrt_le_sqrt ?_
  rw [frob_eq_sum, frob_eq_sum, frob_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (f := fun i j => B i j * B i j), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_apply, ← sq]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
  simpa only [sq] using this

theorem nF_orth {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) : nF U = √r := by
  rw [nF]
  congr 1
  rw [frob_eq_sum, Finset.sum_comm]
  have h2 : ∀ j, ∑ i, U i j * U i j = 1 := fun j => by
    have := congrFun (congrFun hU j) j
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  simp [h2]

theorem nF_mul_diag (A : Matrix (Fin m) (Fin r) ℝ) {d : Fin r → ℝ} {c : ℝ} (hd : ∀ i, |d i| ≤ c) :
    nF (A * Matrix.diagonal d) ≤ c * nF A := by
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨i₀⟩⟩
  · have h1 : A * Matrix.diagonal d = 0 := by ext i j; exact isEmptyElim j
    have h2 : A = 0 := by ext i j; exact isEmptyElim j
    rw [h1, h2, nF_zero, mul_zero]
  have hc : 0 ≤ c := (abs_nonneg _).trans (hd i₀)
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hc (nF_nonneg _), ?_⟩
  rw [mul_pow, nF_sq, frob_eq_sum, frob_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_diagonal]
  have h1 : d j ^ 2 ≤ c ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd j) 2
  nlinarith [mul_self_nonneg (A i j)]

theorem le_nF_diag_mul (A : Matrix (Fin r) (Fin n) ℝ) {d : Fin r → ℝ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, c ≤ d i) :
    c * nF A ≤ nF (Matrix.diagonal d * A) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, nF_sq, frob_eq_sum, frob_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.diagonal_mul]
  have h1 : c ^ 2 ≤ d i ^ 2 := pow_le_pow_left₀ hc (hd i) 2
  nlinarith [mul_self_nonneg (A i j)]

/-- Used for the part of the power above the cutoff in Lemma 9, and for the projectors of Section 5. -/
theorem sfun_lipschitz {f : ℝ → ℝ} (hf : f 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b, 0 ≤ a → 0 ≤ b → |f a - f b| ≤ C * |a - b|) (A B : Matrix (Fin m) (Fin n) ℝ) :
    nF (sfun f A - sfun f B) ≤ C * nF (A - B) := by
  have hc : Coupled (svdU A) (svdV A) (svdU B) (svdV B) := ⟨svdU_orth A, svdV_orth A, svdU_orth B, svdV_orth B⟩
  have h0 : ∀ a, 0 ≤ a → |f a| ≤ C * a := fun a ha => by
    have := h a 0 ha le_rfl
    rwa [hf, sub_zero, sub_zero, abs_of_nonneg ha] at this
  have hsq : ∀ {x y : ℝ}, |x| ≤ y → x * x ≤ y * y := fun {x y} hxy => by
    rw [← abs_mul_abs_self]; exact mul_self_le_mul_self (abs_nonneg _) hxy
  have h1 := hc.frob_sub_le (a := fun i => f (sval A i)) (c := fun i => f (sval A i)) (b := fun i => f (sval B i))
    (d := fun i => f (sval B i)) (a' := fun i => C * sval A i) (c' := fun i => C * sval A i)
    (b' := fun i => C * sval B i) (d' := fun i => C * sval B i)
    (fun i j => by
      have := hsq (h _ _ (sval_nonneg A i) (sval_nonneg B j))
      refine this.trans (le_of_eq ?_)
      rw [mul_mul_mul_comm, abs_mul_abs_self]
      ring)
    (fun i j => by
      refine hsq ((abs_add_le _ _).trans ?_)
      linarith [h0 _ (sval_nonneg A i), h0 _ (sval_nonneg B j)])
    (fun i => hsq (h0 _ (sval_nonneg A i))) (fun j => hsq (h0 _ (sval_nonneg B j)))
  rw [dec_smul, dec_smul, svd_eq, svd_eq, ← smul_sub, frob_smul_left, frob_smul_right, ← mul_assoc] at h1
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hC (nF_nonneg _), ?_⟩
  rw [mul_pow, nF_sq, sq]
  exact h1

/-- The reflection in the span of the columns of `Q`. -/
def refl (Q : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin m) ℝ := (2 : ℝ) • (Q * Qᵀ) - 1

theorem refl_transpose (Q : Matrix (Fin m) (Fin r) ℝ) : (refl Q)ᵀ = refl Q := by
  rw [refl, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one]

theorem refl_mul_frame {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) : refl Q * Q = Q := by
  rw [refl, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.one_mul, two_smul,
    add_sub_cancel_right]

theorem frame_mul_refl {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) : Qᵀ * refl Q = Qᵀ := by
  have := congrArg Matrix.transpose (refl_mul_frame hQ)
  rwa [Matrix.transpose_mul, refl_transpose] at this

theorem refl_mul_self {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) : refl Q * refl Q = 1 := by
  have h1 : refl Q * refl Q = ((2 : ℝ) • (Q * Qᵀ) - 1) * refl Q := rfl
  rw [h1, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul, frame_mul_refl hQ, refl, sub_sub_cancel]

theorem conj_dec (R : Matrix (Fin m) (Fin m) ℝ) (R' : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin m) ι ℝ) (a : ι → ℝ)
    (V : Matrix (Fin n) ι ℝ) : R * dec U a V * R'ᵀ = dec (R * U) a (R' * V) := by
  rw [dec, dec, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

theorem orth_mul {R : Matrix (Fin m) (Fin m) ℝ} (hR : Rᵀ * R = 1) {U : Matrix (Fin m) ι ℝ} (hU : Uᵀ * U = 1) :
    (R * U)ᵀ * (R * U) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul, hU]

/-- Used with the reflections of a frame in Lemma 9. -/
theorem sfun_conj {R : Matrix (Fin m) (Fin m) ℝ} {R' : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) (hR' : R'ᵀ * R' = 1)
    {f : ℝ → ℝ} (hf : f 0 = 0) (G : Matrix (Fin m) (Fin n) ℝ) : sfun f (R * G * R'ᵀ) = R * sfun f G * R'ᵀ := by
  conv_lhs => rw [← svd_eq G, conj_dec]
  rw [sfun_dec (orth_mul hR (svdU_orth G)) (orth_mul hR' (svdV_orth G)) (fun i => sval_nonneg _ _) hf, ← conj_dec]
  rfl

/-- The key estimate behind parts (a) and (b) of Lemma 9 of the written proof: small singular vectors are
nearly orthogonal to the reference spaces. -/
theorem small_vectors {Q : Matrix (Fin m) (Fin r) ℝ} {Q' : Matrix (Fin n) (Fin r) ℝ} {γ : Fin r → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hγ : ∀ i, 4 * μ ≤ γ i) {G : Matrix (Fin m) (Fin n) ℝ} (hG : nF (Qᵀ * G * Q' - Matrix.diagonal γ) ≤ μ)
    {k : ℕ} {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hGe : G = dec U a V) {j : Fin k → ℝ} (hj : ∀ i, (j i = 0 ∨ j i = 1))
    (hja : ∀ i, j i ≠ 0 → a i ≤ μ) :
    2 * μ * (nF (Qᵀ * (U * Matrix.diagonal j)) + nF (Q'ᵀ * (V * Matrix.diagonal j))) ≤
      √k * (nF (Qᵀ * G * (1 - Q' * Q'ᵀ)) + nF (Q'ᵀ * Gᵀ * (1 - Q * Qᵀ))) := by
  -- one half, to be used for `G` and for its transpose
  have half : ∀ {m n : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ} {Q' : Matrix (Fin n) (Fin r) ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
      {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}, nF (Qᵀ * G * Q' - Matrix.diagonal γ) ≤ μ →
      Vᵀ * V = 1 → G = dec U a V → 3 * μ * nF (Q'ᵀ * (V * Matrix.diagonal j)) ≤
        μ * nF (Qᵀ * (U * Matrix.diagonal j)) + nF (Qᵀ * G * (1 - Q' * Q'ᵀ)) * √k := by
    intro m n Q Q' G U V hG hV hGe
    set X := Qᵀ * (U * Matrix.diagonal j)
    set Y := Q'ᵀ * (V * Matrix.diagonal j) with hY
    have h1 : G * V = U * Matrix.diagonal a := by rw [hGe]; exact dec_mul_frame hV a
    have h2 : Matrix.diagonal γ * Y = X * Matrix.diagonal (fun i => a i * j i) - (Qᵀ * G * Q' - Matrix.diagonal γ) * Y -
        Qᵀ * G * (1 - Q' * Q'ᵀ) * (V * Matrix.diagonal j) := by
      have h3 : X * Matrix.diagonal (fun i => a i * j i) = Qᵀ * (G * V) * Matrix.diagonal j := by
        rw [h1]
        simp only [X, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        congr 3
        ext i
        rcases hj i with h | h <;> simp [h]
      rw [h3, hY]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_one]
      abel
    have h4 := le_nF_diag_mul Y (c := 4 * μ) (by positivity) hγ
    rw [h2] at h4
    have h5 : nF (X * Matrix.diagonal fun i => a i * j i) ≤ μ * nF X := by
      refine nF_mul_diag X fun i => ?_
      rcases eq_or_ne (j i) 0 with h | h
      · rw [h, mul_zero, abs_zero]; exact hμ.le
      · rw [(hj i).resolve_left h, mul_one, abs_of_nonneg (ha i)]; exact hja i h
    have h6 : nF ((Qᵀ * G * Q' - Matrix.diagonal γ) * Y) ≤ μ * nF Y :=
      (nF_mul _ _).trans (mul_le_mul_of_nonneg_right hG (nF_nonneg _))
    have h7 : nF (V * Matrix.diagonal j) ≤ √k := by
      refine (nF_mul_diag V (c := 1) fun i => ?_).trans (by rw [one_mul, nF_orth hV])
      rcases hj i with h | h <;> simp [h]
    have h8 : nF (Qᵀ * G * (1 - Q' * Q'ᵀ) * (V * Matrix.diagonal j)) ≤ nF (Qᵀ * G * (1 - Q' * Q'ᵀ)) * √k :=
      (nF_mul _ _).trans (mul_le_mul_of_nonneg_left h7 (nF_nonneg _))
    have h9 := (nF_sub (X * Matrix.diagonal (fun i => a i * j i) - (Qᵀ * G * Q' - Matrix.diagonal γ) * Y)
      (Qᵀ * G * (1 - Q' * Q'ᵀ) * (V * Matrix.diagonal j)))
    have h10 := nF_sub (X * Matrix.diagonal (fun i => a i * j i)) ((Qᵀ * G * Q' - Matrix.diagonal γ) * Y)
    linarith
  have e1 := half hG hV hGe
  have hGt : nF (Q'ᵀ * Gᵀ * Q - Matrix.diagonal γ) ≤ μ := by
    rw [← nF_transpose]
    simpa only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using hG
  have e2 := half hGt hU (by rw [hGe, dec_transpose])
  linarith

end

end SchattenPDeepLinearCriticalExponents
