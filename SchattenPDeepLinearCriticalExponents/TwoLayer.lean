/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.MatrixCurves
public import SchattenPDeepLinearCriticalExponents.EarlyUnique
public import SchattenPDeepLinearCriticalExponents.Lemma9

/-!
# Networks with two layers

For `L = 2` and `1 < p < ∞` the early flow gives a flow of two matrices with `r` columns, `A = W₂ᵀ
U` and `B = W₁ V`, where `M = U diag(s) Vᵀ` is a compact singular value decomposition of the target.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {m n r : ℕ}

/-- Reduces the steepest direction to `r` columns. -/
theorem sdir_mul_frame {p : ℝ≥0} (hp : 1 < p) (X : Matrix (Fin m) (Fin r) ℝ) {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) : sdir p (X * Vᵀ) = sdir p X * Vᵀ := by
  have hp1 := coe_gt hp
  have h1 : (V * svdV X)ᵀ * (V * svdV X) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, svdV_orth]
  have h2 : ∀ a : Fin (svdK X) → ℝ, dec (svdU X) a (svdV X) * Vᵀ = dec (svdU X) a (V * svdV X) := fun a => by
    simp only [dec, Matrix.transpose_mul, Matrix.mul_assoc]
  have h3 : X * Vᵀ = dec (svdU X) (fun i : Fin (svdK X) => sval X i) (V * svdV X) := by rw [← h2, svd_eq]
  have h4 : dnorm p (X * Vᵀ) = dnorm p X := by
    conv_rhs => rw [← svd_eq X]
    rw [h3, dnorm_dec hp1 ENNReal.coe_ne_top (svdU_orth X) h1 fun i => sval_nonneg _ _,
      dnorm_dec hp1 ENNReal.coe_ne_top (svdU_orth X) (svdV_orth X) fun i => sval_nonneg _ _]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have h5 : (0 : ℝ) ^ (1 / ((p : ℝ) - 1)) = 0 := Real.zero_rpow (one_div_pos.2 (by linarith)).ne'
  rw [sdir_eq hp, sdir_eq hp, h4, Matrix.smul_mul]
  congr 1
  rw [h3, sfun_dec (svdU_orth X) h1 (fun i => sval_nonneg _ _) h5, sfun, h2]

theorem sdir_transpose {p : ℝ≥0} (hp : 1 < p) (X : Matrix (Fin m) (Fin n) ℝ) : sdir p Xᵀ = (sdir p X)ᵀ := by
  have hp1 := coe_gt hp
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have h5 : (0 : ℝ) ^ (1 / ((p : ℝ) - 1)) = 0 := Real.zero_rpow (one_div_pos.2 (by linarith)).ne'
  have h3 : Xᵀ = dec (svdV X) (fun i : Fin (svdK X) => sval X i) (svdU X) := by rw [← dec_transpose, svd_eq]
  have h4 : dnorm p Xᵀ = dnorm p X := by
    conv_rhs => rw [← svd_eq X]
    rw [h3, dnorm_dec hp1 ENNReal.coe_ne_top (svdV_orth X) (svdU_orth X) fun i => sval_nonneg _ _,
      dnorm_dec hp1 ENNReal.coe_ne_top (svdU_orth X) (svdV_orth X) fun i => sval_nonneg _ _]
  rw [sdir_eq hp, sdir_eq hp, h4, Matrix.transpose_smul]
  congr 1
  rw [h3, sfun_dec (svdV_orth X) (svdU_orth X) (fun i => sval_nonneg _ _) h5, sfun, dec_transpose]

variable {h : Fin (2 + 1) → ℕ}

/-- The last layer of a network with two layers, transposed and restricted to the left singular vectors of the target. -/
def redA (U : Matrix (Fin (h (Fin.last 2))) (Fin r) ℝ) (W : Layers h) : Matrix (Fin (h 1)) (Fin r) ℝ :=
  (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from lay W 1)ᵀ * U

/-- The first layer of a network with two layers, restricted to the right singular vectors of the target. -/
def redB (V : Matrix (Fin (h 0)) (Fin r) ℝ) (W : Layers h) : Matrix (Fin (h 1)) (Fin r) ℝ :=
  (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from lay W 0) * V

theorem two_suf_one (W : Layers h) : suf W 1 = (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from lay W 1) := by
  have h1 : suf W 1 = suf W (Fin.last 2) * (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from lay W 1) :=
    suf_castSucc W 1
  rw [h1, suf_last, Matrix.one_mul]

theorem two_pre_one (W : Layers h) : pre W 1 = (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from lay W 0) := by
  have h1 := pre_succ W 0
  exact h1.trans (Matrix.mul_one _)

variable {M : Matrix (Fin (h (Fin.last 2))) (Fin (h 0)) ℝ} {U : Matrix (Fin (h (Fin.last 2))) (Fin r) ℝ}
  {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}

theorem two_grad_zero (hM : IsCompactSVD M U s V) (W : Layers h) :
    (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from grad M W 0) = redA U W * Matrix.diagonal s * Vᵀ := by
  have h1 : (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from grad M W 0) = (suf W 1)ᵀ * M * (pre W 0)ᵀ := rfl
  rw [h1, two_suf_one, pre_zero, Matrix.transpose_one, Matrix.mul_one, hM.2.2.2.2, redA]
  simp only [Matrix.mul_assoc]

theorem two_grad_one (hM : IsCompactSVD M U s V) (W : Layers h) :
    (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from grad M W 1) = U * (redB V W * Matrix.diagonal s)ᵀ := by
  have h1 : (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from grad M W 1) =
    (suf W (Fin.last 2))ᵀ * M * (pre W 1)ᵀ := rfl
  rw [h1, two_pre_one, suf_last, Matrix.transpose_one, Matrix.one_mul, hM.2.2.2.2, redB]
  simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.diagonal_transpose]

theorem redA_sub (W W' : Layers h) : redA U (W - W') = redA U W - redA U W' := by
  rw [redA, redA, redA, ← Matrix.sub_mul, ← Matrix.transpose_sub]; rfl

theorem redB_sub (W W' : Layers h) : redB V (W - W') = redB V W - redB V W' := by
  rw [redB, redB, redB, ← Matrix.sub_mul]; rfl

theorem redA_smul (c : ℝ) (W : Layers h) : redA U (c • W) = c • redA U W := by
  rw [redA, redA, ← Matrix.smul_mul, ← Matrix.transpose_smul]; rfl

theorem redB_smul (c : ℝ) (W : Layers h) : redB V (c • W) = c • redB V W := by
  rw [redB, redB, ← Matrix.smul_mul]; rfl

theorem redA_le (hU : Uᵀ * U = 1) (W : Layers h) : nF (redA U W) ≤ √r * layF h * ‖W‖ := by
  refine (nF_mul _ _).trans ?_
  rw [nF_transpose, nF_orth hU]
  have h1 : nF (lay W 1) ≤ layF h * ‖W‖ := nF_lay_le W 1
  calc _ ≤ layF h * ‖W‖ * √r := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem redB_le (hV : Vᵀ * V = 1) (W : Layers h) : nF (redB V W) ≤ √r * layF h * ‖W‖ := by
  refine (nF_mul _ _).trans ?_
  rw [nF_orth hV]
  have h1 : nF (lay W 0) ≤ layF h * ‖W‖ := nF_lay_le W 0
  calc _ ≤ layF h * ‖W‖ * √r := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The step from the flow to (5.1). -/
theorem GFlow.reduced {p : ℝ≥0} (hp : 1 < p) (hM : IsCompactSVD M U s V) {W : ℝ → Layers h} (hW : GFlow p M 0 W) :
    Reduced p s (√r * layF h * layBound h) (fun t => redA U (W t)) fun t => redB V (W t) := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hS := hW.speed hp1
  have hc : 0 ≤ √r * layF h := mul_nonneg (Real.sqrt_nonneg _) (layF_nonneg h)
  have hlip : ∀ t t', 0 ≤ t → 0 ≤ t' → ‖W t - W t'‖ ≤ layBound h * |t - t'| := fun t t' ht ht' => by
    rcases le_total t t' with h1 | h1
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]; exact hS.norm_sub_le hp0 ht h1
    · rw [abs_of_nonneg (sub_nonneg.2 h1)]; exact hS.norm_sub_le hp0 ht' h1
  refine ⟨fun t t' ht ht' => ?_, fun t t' ht ht' => ?_, ?_⟩
  · rw [← redA_sub, mul_assoc]
    exact (redA_le hM.1 _).trans (mul_le_mul_of_nonneg_left (hlip t t' ht ht') hc)
  · rw [← redB_sub, mul_assoc]
    exact (redB_le hM.2.1 _).trans (mul_le_mul_of_nonneg_left (hlip t t' ht ht') hc)
  filter_upwards [hW.1.ae_hasDerivAt, hW.2] with t hd hs
  constructor
  · intro hne
    have h1 : grad M (W t) 1 ≠ 0 := fun h0 => hne (by
      have h2 := two_grad_one hM (W t)
      have h3 : (0 : Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ) = U * (redB V (W t) * Matrix.diagonal s)ᵀ :=
        (show (0 : Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ) = (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from
          grad M (W t) 1) from h0.symm).trans h2
      have h4 := congrArg (fun Z => (Uᵀ * Z)ᵀ) h3
      simp only [← Matrix.mul_assoc, hM.1, Matrix.one_mul, Matrix.mul_zero, Matrix.transpose_zero,
        Matrix.transpose_transpose] at h4
      exact h4.symm)
    have h2 : (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from lay (velocity W t) 1) =
        U * (sdir p (redB V (W t) * Matrix.diagonal s))ᵀ := by
      have h3 := early_velocity hp (hs 1) h1
      have h4 : (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from lay (velocity W t) 1) =
        sdir p (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from grad M (W t) 1) := h3
      rw [h4, two_grad_one hM, ← Matrix.transpose_transpose U, ← Matrix.transpose_mul, sdir_transpose hp,
        Matrix.transpose_transpose U, sdir_mul_frame hp _ hM.1, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h3 : MD (fun τ => (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from lay (W τ) 1)ᵀ)
        (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from lay (velocity W t) 1)ᵀ t := fun i j => hd 1 j i
    have h4 := h3.mul_const U
    rw [h2, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hM.1, Matrix.mul_one] at h4
    exact h4
  · intro hne
    have h1 : grad M (W t) 0 ≠ 0 := fun h0 => hne (by
      have h2 := two_grad_zero hM (W t)
      have h3 : (0 : Matrix (Fin (h 1)) (Fin (h 0)) ℝ) = redA U (W t) * Matrix.diagonal s * Vᵀ :=
        (show (0 : Matrix (Fin (h 1)) (Fin (h 0)) ℝ) = (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from
          grad M (W t) 0) from h0.symm).trans h2
      have h4 := congrArg (fun Z => Z * V) h3
      simp only [Matrix.zero_mul] at h4
      rw [Matrix.mul_assoc _ Vᵀ, hM.2.1, Matrix.mul_one] at h4
      exact h4.symm)
    have h2 : (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from lay (velocity W t) 0) =
        sdir p (redA U (W t) * Matrix.diagonal s) * Vᵀ := by
      have h3 := early_velocity hp (hs 0) h1
      have h4 : (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from lay (velocity W t) 0) =
        sdir p (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from grad M (W t) 0) := h3
      rw [h4, two_grad_zero hM, sdir_mul_frame hp _ hM.2.1]
    have h3 : MD (fun τ => (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from lay (W τ) 0))
        (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from lay (velocity W t) 0) t := fun i j => hd 0 i j
    have h4 := h3.mul_const V
    rw [h2, Matrix.mul_assoc, hM.2.1, Matrix.mul_one] at h4
    exact h4

end SchattenPDeepLinearCriticalExponents
