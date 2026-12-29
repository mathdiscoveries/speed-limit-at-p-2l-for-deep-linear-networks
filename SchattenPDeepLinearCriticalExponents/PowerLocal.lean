/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Cutoff

/-!
# The power function near a matrix with a spectral gap

Parts (a), (b) and (c) of Lemma 9 of the written proof on the level of single matrices, for the
power `x ^ e` with `0 < e ≤ 1` of the singular values, near a matrix `Q diag(γ) Q'ᵀ` with
orthonormal columns and positive `γ`. The power is not Lipschitz near matrices of lower rank if `e <
1`, but two estimates survive: one for the off-diagonal defect, and one for block diagonal matrices.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {m n r : ℕ}

/-- The part of the power `a ^ e` above the cutoff `μ`. -/
def bigPart (e μ a : ℝ) : ℝ := a ^ e * min 1 (max 0 (2 * a / μ - 1))

/-- The part of the power `a ^ e` below the cutoff `μ`. -/
def smallPart (e μ a : ℝ) : ℝ := a ^ e - bigPart e μ a

theorem cut_bounds (x : ℝ) : 0 ≤ min 1 (max 0 x) ∧ min 1 (max 0 x) ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem smallPart_nonneg {e μ a : ℝ} (ha : 0 ≤ a) : 0 ≤ smallPart e μ a := by
  have h1 := cut_bounds (2 * a / μ - 1)
  have h2 : 0 ≤ a ^ e := Real.rpow_nonneg ha _
  unfold smallPart bigPart
  nlinarith

theorem smallPart_le {e μ a : ℝ} (ha : 0 ≤ a) : smallPart e μ a ≤ a ^ e := by
  have h1 := cut_bounds (2 * a / μ - 1)
  have h2 : 0 ≤ a ^ e := Real.rpow_nonneg ha _
  unfold smallPart bigPart
  nlinarith

theorem smallPart_eq_zero {e μ a : ℝ} (hμ : 0 < μ) (ha : μ ≤ a) : smallPart e μ a = 0 := by
  have h1 : 1 ≤ 2 * a / μ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hμ]; linarith
  rw [smallPart, bigPart, max_eq_right (by linarith), min_eq_left h1, mul_one, sub_self]

theorem bigPart_lipschitz {e μ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hμ : 0 < μ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |bigPart e μ a - bigPart e μ b| ≤ 5 * (μ / 2) ^ (e - 1) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this b a hb ha (le_of_not_ge hab)
  set χ : ℝ → ℝ := fun x => min 1 (max 0 (2 * x / μ - 1)) with hχ
  have hχ0 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => cut_bounds _
  have hχm : χ a ≤ χ b := min_le_min le_rfl (max_le_max le_rfl (by
    have : 2 * a / μ ≤ 2 * b / μ := by gcongr
    linarith))
  have hχz : ∀ x, x ≤ μ / 2 → χ x = 0 := fun x hx => by
    have h1 : 2 * x / μ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hμ]; linarith
    simp only [hχ]; rw [max_eq_left h1, min_eq_right zero_le_one]
  have hχo : ∀ x, μ ≤ x → χ x = 1 := fun x hx => by
    have h1 : 1 ≤ 2 * x / μ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hμ]; linarith
    simp only [hχ]; rw [max_eq_right (by linarith), min_eq_left h1]
  set D := (μ / 2) ^ (e - 1) with hD
  have hD0 : 0 < D := by positivity
  have hpow : ∀ x, μ / 2 < x → x ^ (e - 1) ≤ D := fun x hx =>
    Real.rpow_le_rpow_of_nonpos (by positivity) hx.le (by linarith)
  have hmono : a ^ e ≤ b ^ e := Real.rpow_le_rpow ha hab he.le
  have hd : 0 ≤ b - a := by linarith
  have h1 : χ a * (b ^ e - a ^ e) ≤ D * (b - a) := by
    rcases le_or_gt a (μ / 2) with h | h
    · rw [hχz a h, zero_mul]; positivity
    · have ha0 : 0 < a := lt_trans (by positivity) h
      have h2 : b ^ e - a ^ e ≤ a ^ (e - 1) * (b - a) := by
        have h3 : (b / a) ^ e ≤ b / a := by
          conv_rhs => rw [← Real.rpow_one (b / a)]
          exact Real.rpow_le_rpow_of_exponent_le ((one_le_div ha0).2 hab) he1
        rw [Real.div_rpow hb ha0.le, div_le_div_iff₀ (Real.rpow_pos_of_pos ha0 _) ha0] at h3
        rw [Real.rpow_sub_one ha0.ne', div_mul_eq_mul_div, le_div_iff₀ ha0]
        nlinarith
      calc χ a * (b ^ e - a ^ e) ≤ 1 * (b ^ e - a ^ e) := mul_le_mul_of_nonneg_right (hχ0 a).2 (by linarith)
        _ ≤ a ^ (e - 1) * (b - a) := by rw [one_mul]; exact h2
        _ ≤ D * (b - a) := mul_le_mul_of_nonneg_right (hpow a h) hd
  have h2 : b ^ e * (χ b - χ a) ≤ 4 * D * (b - a) := by
    rcases le_or_gt b (μ / 2) with h | h
    · rw [hχz b h, hχz a (hab.trans h), sub_self, mul_zero]; positivity
    · have hb0 : 0 < b := lt_trans (by positivity) h
      have h3 : b ^ e ≤ D * b := by
        have h4 := mul_le_mul_of_nonneg_right (hpow b h) hb0.le
        rwa [Real.rpow_sub_one hb0.ne', div_mul_cancel₀ _ hb0.ne'] at h4
      have h5 : b * (χ b - χ a) ≤ 4 * (b - a) := by
        rcases le_or_gt μ a with h6 | h6
        · rw [hχo a h6, hχo b (h6.trans hab), sub_self, mul_zero]; positivity
        · rcases le_or_gt b (2 * μ) with h7 | h7
          · have h8 : χ b - χ a ≤ 2 * (b - a) / μ := by
              have h9 := abs_min_sub_min_le_max (1 : ℝ) (max 0 (2 * b / μ - 1)) 1 (max 0 (2 * a / μ - 1))
              have h10 := abs_max_sub_max_le_max (0 : ℝ) (2 * b / μ - 1) 0 (2 * a / μ - 1)
              have h11 : |2 * b / μ - 1 - (2 * a / μ - 1)| = 2 * (b - a) / μ := by
                rw [show 2 * b / μ - 1 - (2 * a / μ - 1) = 2 * (b - a) / μ by ring]
                exact abs_of_nonneg (by positivity)
              have h12 : 0 ≤ 2 * (b - a) / μ := by positivity
              rw [sub_self, abs_zero, h11, max_eq_right h12] at h10
              rw [sub_self, abs_zero] at h9
              exact (le_abs_self _).trans (h9.trans (max_le h12 h10))
            calc b * (χ b - χ a) ≤ (2 * μ) * (2 * (b - a) / μ) := mul_le_mul h7 h8 (by linarith) (by positivity)
              _ = 4 * (b - a) := by field_simp; ring
          · have h8 : χ b - χ a ≤ 1 := by linarith [(hχ0 b).2, (hχ0 a).1]
            nlinarith
      calc b ^ e * (χ b - χ a) ≤ D * b * (χ b - χ a) := mul_le_mul_of_nonneg_right h3 (by linarith)
        _ = D * (b * (χ b - χ a)) := by ring
        _ ≤ D * (4 * (b - a)) := mul_le_mul_of_nonneg_left h5 hD0.le
        _ = _ := by ring
  have h3 : bigPart e μ b - bigPart e μ a = b ^ e * (χ b - χ a) + χ a * (b ^ e - a ^ e) := by
    change b ^ e * χ b - a ^ e * χ a = _
    ring
  have h4 : 0 ≤ bigPart e μ b - bigPart e μ a := by
    rw [h3]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg hb _) (by linarith)) (mul_nonneg (hχ0 a).1 (by linarith))
  rw [abs_sub_comm, abs_of_nonneg h4, abs_sub_comm a, abs_of_nonneg hd, h3]
  linarith

theorem sfun_split {e μ : ℝ} (G : Matrix (Fin m) (Fin n) ℝ) :
    sfun (fun x => x ^ e) G = sfun (bigPart e μ) G + sfun (smallPart e μ) G := by
  rw [sfun, sfun, sfun, ← dec_add]
  congr 1
  funext i
  rw [smallPart, add_sub_cancel]

theorem bigPart_zero {e μ : ℝ} (he : 0 < e) : bigPart e μ 0 = 0 := by rw [bigPart, Real.zero_rpow he.ne', zero_mul]

theorem smallPart_zero {e μ : ℝ} (he : 0 < e) : smallPart e μ 0 = 0 := by
  rw [smallPart, bigPart_zero he, Real.zero_rpow he.ne', sub_zero]

variable {Q : Matrix (Fin m) (Fin r) ℝ} {Q' : Matrix (Fin n) (Fin r) ℝ}

/-- The part below the cutoff in parts (a) and (b) of Lemma 9. -/
theorem small_components (hQ : Qᵀ * Q = 1) (hQ' : Q'ᵀ * Q' = 1) {γ : Fin r → ℝ} {e μ : ℝ} (he : 0 < e) (hμ : 0 < μ)
    (hγ : ∀ i, 4 * μ ≤ γ i) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Matrix (Fin m) (Fin n) ℝ,
      nF (Qᵀ * G * Q' - Matrix.diagonal γ) ≤ μ →
        nF (Qᵀ * sfun (smallPart e μ) G) + nF (sfun (smallPart e μ) G * Q') ≤
          C * (nF (Qᵀ * G * (1 - Q' * Q'ᵀ)) + nF (Q'ᵀ * Gᵀ * (1 - Q * Qᵀ))) := by
  refine ⟨μ ^ e * √n * √n / (2 * μ), by positivity, fun G hG => ?_⟩
  set U := svdU G
  set V := svdV G
  set j : Fin (svdK G) → ℝ := fun i => if sval G i < μ then 1 else 0 with hj
  have hj1 : ∀ i, j i = 0 ∨ j i = 1 := fun i => by
    simp only [hj]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h1 := small_vectors hμ hγ hG (svdU_orth G) (svdV_orth G) (fun i => sval_nonneg G i) (svd_eq G).symm hj1 (by
    intro i hi
    by_contra hcon
    push Not at hcon
    exact hi (ite_eq_right (not_lt.2 hcon.le)))
  set X := Qᵀ * (U * Matrix.diagonal j)
  set Y := Q'ᵀ * (V * Matrix.diagonal j)
  set d : Fin (svdK G) → ℝ := fun i => smallPart e μ (sval G i) with hd
  have hjd : ∀ i, j i * d i = d i := fun i => by
    simp only [hj, hd]; split_ifs with h
    · rw [one_mul]
    · rw [zero_mul, smallPart_eq_zero hμ (not_lt.1 h)]
  have hdb : ∀ i, |d i| ≤ μ ^ e := fun i => by
    rw [abs_of_nonneg (smallPart_nonneg (sval_nonneg G i))]
    rcases le_or_gt μ (sval G i) with h | h
    · rw [smallPart_eq_zero hμ h]; positivity
    · exact (smallPart_le (sval_nonneg G i)).trans (Real.rpow_le_rpow (sval_nonneg G i) h.le he.le)
  have hk : √(svdK G) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast svdK_le G)
  have hV : nF (V * Matrix.diagonal d) ≤ μ ^ e * √n :=
    (nF_mul_diag V hdb).trans (mul_le_mul_of_nonneg_left (by rw [nF_orth (svdV_orth G)]; exact hk) (by positivity))
  have hU : nF (U * Matrix.diagonal d) ≤ μ ^ e * √n :=
    (nF_mul_diag U hdb).trans (mul_le_mul_of_nonneg_left (by rw [nF_orth (svdU_orth G)]; exact hk) (by positivity))
  have hdj : Matrix.diagonal j * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact hjd i
  have hdj' : Matrix.diagonal d * Matrix.diagonal j = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; rw [mul_comm]; exact hjd i
  have e1 : Qᵀ * sfun (smallPart e μ) G = X * (V * Matrix.diagonal d)ᵀ := by
    change Qᵀ * (U * Matrix.diagonal d * Vᵀ) = Qᵀ * (U * Matrix.diagonal j) * _
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    conv_lhs => rw [← hdj]
    simp only [Matrix.mul_assoc]
  have e2 : sfun (smallPart e μ) G * Q' = U * Matrix.diagonal d * Yᵀ := by
    change U * Matrix.diagonal d * Vᵀ * Q' = U * Matrix.diagonal d * (Q'ᵀ * (V * Matrix.diagonal j))ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose]
    conv_lhs => rw [← hdj']
    simp only [Matrix.mul_assoc]
  have b1 : nF (Qᵀ * sfun (smallPart e μ) G) ≤ nF X * (μ ^ e * √n) := by
    rw [e1]; refine (nF_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (nF_nonneg _)); rw [nF_transpose]; exact hV
  have b2 : nF (sfun (smallPart e μ) G * Q') ≤ nF Y * (μ ^ e * √n) := by
    rw [e2]
    refine (nF_mul _ _).trans ?_
    rw [nF_transpose, mul_comm (nF Y)]
    exact mul_le_mul_of_nonneg_right hU (nF_nonneg _)
  set z := nF (Qᵀ * G * (1 - Q' * Q'ᵀ)) + nF (Q'ᵀ * Gᵀ * (1 - Q * Qᵀ)) with hz
  have hz0 : 0 ≤ z := add_nonneg (nF_nonneg _) (nF_nonneg _)
  have h2 : nF X + nF Y ≤ √n * z / (2 * μ) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk hz0
    linarith
  calc _ ≤ (nF X + nF Y) * (μ ^ e * √n) := by linarith
    _ ≤ √n * z / (2 * μ) * (μ ^ e * √n) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem half_defect (hQ : Qᵀ * Q = 1) (G : Matrix (Fin m) (Fin n) ℝ) :
    Qᵀ * G * (1 - Q' * Q'ᵀ) = (1 / 2 : ℝ) • (Qᵀ * (G - refl Q * G * refl Q')) := by
  have h1 : Qᵀ * (refl Q * G * refl Q') = Qᵀ * G * refl Q' := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, frame_mul_refl hQ]
  rw [Matrix.mul_sub Qᵀ, h1, refl, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem conj_refl_transpose (G : Matrix (Fin m) (Fin n) ℝ) : (refl Q * G * refl Q')ᵀ = refl Q' * Gᵀ * refl Q := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, refl_transpose, refl_transpose, Matrix.mul_assoc]

theorem half_defect_le (hQ : Qᵀ * Q = 1) (hQ' : Q'ᵀ * Q' = 1) (G : Matrix (Fin m) (Fin n) ℝ) :
    nF (Qᵀ * G * (1 - Q' * Q'ᵀ)) + nF (Q'ᵀ * Gᵀ * (1 - Q * Qᵀ)) ≤ √r * nF (G - refl Q * G * refl Q') := by
  have h1 : nF (Qᵀ * G * (1 - Q' * Q'ᵀ)) ≤ 1 / 2 * (√r * nF (G - refl Q * G * refl Q')) := by
    rw [half_defect hQ, nF_smul, abs_of_pos one_half_pos]
    refine mul_le_mul_of_nonneg_left ((nF_mul _ _).trans ?_) one_half_pos.le
    rw [nF_transpose, nF_orth hQ]
  have h2 : nF (Q'ᵀ * Gᵀ * (1 - Q * Qᵀ)) ≤ 1 / 2 * (√r * nF (G - refl Q * G * refl Q')) := by
    rw [half_defect hQ', nF_smul, abs_of_pos one_half_pos]
    refine mul_le_mul_of_nonneg_left ((nF_mul _ _).trans ?_) one_half_pos.le
    rw [nF_transpose, nF_orth hQ', ← conj_refl_transpose, ← Matrix.transpose_sub, nF_transpose]
  linarith

theorem conj_defect (A : Matrix (Fin m) (Fin n) ℝ) : A - refl Q * A * refl Q' =
    (2 : ℝ) • (Q * (Qᵀ * A)) + (2 : ℝ) • (A * Q' * Q'ᵀ) - (4 : ℝ) • (Q * (Qᵀ * A) * (Q' * Q'ᵀ)) := by
  simp only [refl, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Part (a) of Lemma 9 for the power. -/
theorem power_offdiag (hQ : Qᵀ * Q = 1) (hQ' : Q'ᵀ * Q' = 1) {γ : Fin r → ℝ} {e μ : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hμ : 0 < μ) (hγ : ∀ i, 4 * μ ≤ γ i) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Matrix (Fin m) (Fin n) ℝ,
      nF (Qᵀ * G * Q' - Matrix.diagonal γ) ≤ μ →
        nF (sfun (fun x => x ^ e) G - refl Q * sfun (fun x => x ^ e) G * refl Q') ≤
          C * nF (G - refl Q * G * refl Q') := by
  obtain ⟨C, hC, h1⟩ := small_components hQ hQ' he hμ hγ
  set B := 5 * (μ / 2) ^ (e - 1) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B + (2 * √r + 4 * √r * (√r * √r)) * (C * √r), by positivity, fun G hG => ?_⟩
  set Δ := nF (G - refl Q * G * refl Q')
  have hR : (refl Q)ᵀ * refl Q = 1 := by rw [refl_transpose, refl_mul_self hQ]
  have hR' : (refl Q')ᵀ * refl Q' = 1 := by rw [refl_transpose, refl_mul_self hQ']
  have hb : nF (sfun (bigPart e μ) G - refl Q * sfun (bigPart e μ) G * refl Q') ≤ B * Δ := by
    have h2 := sfun_conj hR hR' (bigPart_zero (μ := μ) he) G
    rw [refl_transpose] at h2
    rw [← h2]
    exact sfun_lipschitz (bigPart_zero he) hB0 (bigPart_lipschitz he he1 hμ) _ _
  have hs : nF (sfun (smallPart e μ) G - refl Q * sfun (smallPart e μ) G * refl Q') ≤
      (2 * √r + 4 * √r * (√r * √r)) * (C * (√r * Δ)) := by
    have h2 := (h1 G hG).trans (mul_le_mul_of_nonneg_left (half_defect_le hQ hQ' G) hC)
    rw [conj_defect]
    set A := sfun (smallPart e μ) G
    have h3 : nF (Q * (Qᵀ * A)) ≤ √r * nF (Qᵀ * A) := (nF_mul _ _).trans (by rw [nF_orth hQ])
    have h4 : nF (A * Q' * Q'ᵀ) ≤ nF (A * Q') * √r := (nF_mul _ _).trans (by rw [nF_transpose, nF_orth hQ'])
    have h5 : nF (Q * (Qᵀ * A) * (Q' * Q'ᵀ)) ≤ √r * nF (Qᵀ * A) * (√r * √r) :=
      (nF_mul _ _).trans (mul_le_mul h3 ((nF_mul _ _).trans (by rw [nF_transpose, nF_orth hQ'])) (nF_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (nF_nonneg _)))
    have h6 := nF_sub ((2 : ℝ) • (Q * (Qᵀ * A)) + (2 : ℝ) • (A * Q' * Q'ᵀ)) ((4 : ℝ) • (Q * (Qᵀ * A) * (Q' * Q'ᵀ)))
    have h7 := nF_add ((2 : ℝ) • (Q * (Qᵀ * A))) ((2 : ℝ) • (A * Q' * Q'ᵀ))
    rw [nF_smul, nF_smul, abs_of_pos two_pos] at h7
    rw [nF_smul, abs_of_pos four_pos] at h6
    have h8 : 0 ≤ nF (Qᵀ * A) := nF_nonneg _
    have h9 : 0 ≤ nF (A * Q') := nF_nonneg _
    have h10 : 0 ≤ 4 * √r * (√(r : ℝ) * √r) := by positivity
    calc _ ≤ (2 * √r + 4 * √r * (√r * √r)) * (nF (Qᵀ * A) + nF (A * Q')) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [sfun_split (μ := μ), Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
  refine (nF_add _ _).trans ((add_le_add hb hs).trans (le_of_eq (by ring)))

/-- Parts (b) and (c) of Lemma 9 for the power. -/
theorem power_block (hQ : Qᵀ * Q = 1) (hQ' : Q'ᵀ * Q' = 1) {γ : Fin r → ℝ} {e μ : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hμ : 0 < μ) (hγ : ∀ i, 4 * μ ≤ γ i) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G : Matrix (Fin m) (Fin n) ℝ,
      nF (Qᵀ * G * Q' - Matrix.diagonal γ) ≤ μ → refl Q * G * refl Q' = G → ∀ γ' : Fin r → ℝ, (∀ i, μ ≤ γ' i) →
        nF (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) (dec Q γ' Q')) ≤
          C * nF (G - dec Q γ' Q') + C * nF ((1 - Q * Qᵀ) * G * (1 - Q' * Q'ᵀ)) ^ e := by
  set B := 5 * (μ / 2) ^ (e - 1) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B + (√n * √n) ^ e * (√n * √n), by positivity, fun G hG hRG γ' hγ' => ?_⟩
  set c := nF ((1 - Q * Qᵀ) * G * (1 - Q' * Q'ᵀ)) with hc
  have hc0 : 0 ≤ c := nF_nonneg _
  have hγ0 : ∀ i, 0 ≤ γ' i := fun i => hμ.le.trans (hγ' i)
  have hs0 : sfun (smallPart e μ) (dec Q γ' Q') = 0 := by
    rw [sfun_dec hQ hQ' hγ0 (smallPart_zero he)]
    have : (fun i => smallPart e μ (γ' i)) = 0 := funext fun i => smallPart_eq_zero hμ (hγ' i)
    rw [this, dec]; simp
  have hb : nF (sfun (bigPart e μ) G - sfun (bigPart e μ) (dec Q γ' Q')) ≤ B * nF (G - dec Q γ' Q') :=
    sfun_lipschitz (bigPart_zero he) hB0 (bigPart_lipschitz he he1 hμ) _ _
  have hs : nF (sfun (smallPart e μ) G) ≤ (√n * √n) ^ e * (√n * √n) * c ^ e := by
    set U := svdU G
    set V := svdV G
    set j : Fin (svdK G) → ℝ := fun i => if sval G i < μ then 1 else 0 with hj
    have hj1 : ∀ i, j i = 0 ∨ j i = 1 := fun i => by
      simp only [hj]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have h1 := small_vectors hμ hγ hG (svdU_orth G) (svdV_orth G) (fun i => sval_nonneg G i) (svd_eq G).symm hj1 (by
      intro i hi
      by_contra hcon
      push Not at hcon
      exact hi (ite_eq_right (not_lt.2 hcon.le)))
    have h2 := half_defect_le hQ hQ' G
    rw [hRG, sub_self, nF_zero, mul_zero] at h2
    have h3 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (svdK G)) h2
    have hX0 := nF_nonneg (Qᵀ * (U * Matrix.diagonal j))
    have hY0 := nF_nonneg (Q'ᵀ * (V * Matrix.diagonal j))
    have hsum : nF (Qᵀ * (U * Matrix.diagonal j)) + nF (Q'ᵀ * (V * Matrix.diagonal j)) ≤ 0 :=
      nonpos_of_mul_nonpos_right (h1.trans h3) (by positivity)
    have hX : Qᵀ * (U * Matrix.diagonal j) = 0 := nF_eq_zero.1 (by linarith)
    have hY : Q'ᵀ * (V * Matrix.diagonal j) = 0 := nF_eq_zero.1 (by linarith)
    have hk : √(svdK G) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast svdK_le G)
    have hjb : ∀ i, |j i| ≤ 1 := fun i => by rcases hj1 i with h | h <;> simp [h]
    have hUj : nF (U * Matrix.diagonal j) ≤ √n := by
      refine (nF_mul_diag U hjb).trans ?_
      rw [one_mul, nF_orth (svdU_orth G)]; exact hk
    have hVj : nF (V * Matrix.diagonal j) ≤ √n := by
      refine (nF_mul_diag V hjb).trans ?_
      rw [one_mul, nF_orth (svdV_orth G)]; exact hk
    have hGV : G * V = U * Matrix.diagonal fun i : Fin (svdK G) => sval G i := by
      have h4 := dec_mul_frame (A := svdU G) (svdV_orth G) fun i : Fin (svdK G) => sval G i
      rwa [svd_eq G] at h4
    have hent : (U * Matrix.diagonal j)ᵀ * ((1 - Q * Qᵀ) * G * (1 - Q' * Q'ᵀ)) * (V * Matrix.diagonal j) =
        Matrix.diagonal fun i => j i * (sval G i * j i) := by
      have h4 : (1 - Q' * Q'ᵀ) * (V * Matrix.diagonal j) = V * Matrix.diagonal j := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hY, Matrix.mul_zero, sub_zero]
      have h5 : (U * Matrix.diagonal j)ᵀ * (1 - Q * Qᵀ) = (U * Matrix.diagonal j)ᵀ := by
        have h6 := congrArg Matrix.transpose hX
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h6
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h6, Matrix.zero_mul, sub_zero]
      calc _ = (U * Matrix.diagonal j)ᵀ * (1 - Q * Qᵀ) * (G * ((1 - Q' * Q'ᵀ) * (V * Matrix.diagonal j))) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal j * (Uᵀ * U) * Matrix.diagonal (fun i : Fin (svdK G) => sval G i) * Matrix.diagonal j := by
            rw [h4, h5, ← Matrix.mul_assoc G, hGV, Matrix.transpose_mul, Matrix.diagonal_transpose]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [svdU_orth G, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; funext i; ring
    have hsv : ∀ i : Fin (svdK G), |smallPart e μ (sval G i)| ≤ (√n * √n * c) ^ e := by
      intro i
      rw [abs_of_nonneg (smallPart_nonneg (sval_nonneg G i))]
      rcases le_or_gt μ (sval G i) with h | h
      · rw [smallPart_eq_zero hμ h]; positivity
      · refine (smallPart_le (sval_nonneg G i)).trans (Real.rpow_le_rpow (sval_nonneg G i) ?_ he.le)
        have h4 := abs_entry_le_nF ((U * Matrix.diagonal j)ᵀ * ((1 - Q * Qᵀ) * G * (1 - Q' * Q'ᵀ)) *
          (V * Matrix.diagonal j)) i i
        have h5 : j i = 1 := ite_eq_left h
        rw [hent, Matrix.diagonal_apply_eq, h5, mul_one, one_mul, abs_of_nonneg (sval_nonneg G i), ← hent] at h4
        refine h4.trans ((nF_mul _ _).trans ?_)
        calc _ ≤ √n * c * √n := by
              refine mul_le_mul ((nF_mul _ _).trans ?_) hVj (nF_nonneg _) (by positivity)
              rw [nF_transpose]
              exact mul_le_mul_of_nonneg_right hUj hc0
          _ = _ := by ring
    change nF (U * Matrix.diagonal (fun i : Fin (svdK G) => smallPart e μ (sval G i)) * Vᵀ) ≤ _
    refine (nF_mul _ _).trans ?_
    rw [nF_transpose, nF_orth (svdV_orth G)]
    calc _ ≤ (√n * √n * c) ^ e * √n * √n := by
          refine mul_le_mul ((nF_mul_diag U hsv).trans ?_) hk (Real.sqrt_nonneg _) (by positivity)
          rw [nF_orth (svdU_orth G)]
          exact mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) hc0]; ring
  rw [sfun_split (μ := μ) G, sfun_split (μ := μ) (dec Q γ' Q'), hs0, add_zero, add_sub_right_comm]
  have h1 : 0 ≤ nF (G - dec Q γ' Q') := nF_nonneg _
  have h2 : 0 ≤ c ^ e := by positivity
  have h3 : 0 ≤ (√n * √n) ^ e * (√(n : ℝ) * √n) := by positivity
  calc _ ≤ B * nF (G - dec Q γ' Q') + (√n * √n) ^ e * (√n * √n) * c ^ e := (nF_add _ _).trans (add_le_add hb hs)
    _ ≤ _ := by nlinarith [mul_nonneg h3 h1, mul_nonneg hB0 h2]

end

end SchattenPDeepLinearCriticalExponents
