/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.StaticPair
public import SchattenPDeepLinearCriticalExponents.MatrixCurves

/-!
# The functional along two solutions

The functional that compares two solutions of the reduced early flow, its derivative at almost every
time, and the absolute continuity of its parts.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {m r : ℕ}

/-- The part of the difference `δ` outside the range of the projector at `B(t) diag(s) / (T₀ + t)`. -/
def outP (s : Fin r → ℝ) (μ T₀ : ℝ) (B δ : ℝ → Matrix (Fin m) (Fin r) ℝ) (t : ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  δ t - Pp μ ((T₀ + t)⁻¹ • B t * Matrix.diagonal s) (δ t)

/-- The functional `pairF` along two solutions, without the division by the time. -/
def curveF (s : Fin r → ℝ) (μ κ T₀ : ℝ) (A B δA δB : ℝ → Matrix (Fin m) (Fin r) ℝ) (t : ℝ) : ℝ :=
  frob (δA t) (δB t * Matrix.diagonal s) - κ * (frob (outP s μ T₀ B δA t) (outP s μ T₀ B δA t) +
    frob (outP s μ T₀ A δB t) (outP s μ T₀ A δB t))

theorem outP_smul {s : Fin r → ℝ} {μ T₀ τ t : ℝ} {B δ : ℝ → Matrix (Fin m) (Fin r) ℝ} {α : Matrix (Fin m) (Fin r) ℝ}
    (hδ : δ t = τ • α) : outP s μ T₀ B δ t = τ • (α - Pp μ ((T₀ + t)⁻¹ • B t * Matrix.diagonal s) α) := by
  rw [outP, hδ, Pp_smul, smul_sub]

theorem curveF_eq {s : Fin r → ℝ} {μ κ T₀ τ t : ℝ} {A B δA δB : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {α β : Matrix (Fin m) (Fin r) ℝ} (hA : δA t = τ • α) (hB : δB t = τ • β) :
    curveF s μ κ T₀ A B δA δB t = τ ^ 2 * pairF s μ κ ((T₀ + t)⁻¹ • A t) ((T₀ + t)⁻¹ • B t) α β := by
  rw [curveF, outP_smul hA, outP_smul hB, hA, hB, pairF, nF_sq, nF_sq]
  simp only [Matrix.smul_mul, frob_smul_left, frob_smul_right]
  ring

theorem curveF_deriv {s : Fin r → ℝ} {μ κ T₀ t : ℝ} {A B δA δB : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {gA gB wA wB : Matrix (Fin m) (Fin r) ℝ} (hA : MD δA gA t) (hB : MD δB gB t) (hwA : MD (outP s μ T₀ B δA) wA t)
    (hwB : MD (outP s μ T₀ A δB) wB t) : HasDerivAt (curveF s μ κ T₀ A B δA δB)
      (frob gA (δB t * Matrix.diagonal s) + frob (δA t) (gB * Matrix.diagonal s) -
        2 * κ * (frob (outP s μ T₀ B δA t) wA + frob (outP s μ T₀ A δB t) wB)) t := by
  have h1 := hasDerivAt_frob hA (hB.mul_const (Matrix.diagonal s))
  have h2 := hasDerivAt_frob hwA hwA
  have h3 := hasDerivAt_frob hwB hwB
  have h4 := h1.sub ((h2.add h3).const_mul κ)
  refine h4.congr_deriv ?_
  rw [frob_comm wA, frob_comm wB]
  ring

theorem scaled_diff {T₀ t : ℝ} (hT : 0 < T₀ + t) (A A' : Matrix (Fin m) (Fin r) ℝ) :
    A - A' = (T₀ + t) • ((T₀ + t)⁻¹ • A - (T₀ + t)⁻¹ • A') := by
  rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hT.ne', one_smul, one_smul]

theorem mul_diag_smul {T₀ t : ℝ} (s : Fin r → ℝ) (A : Matrix (Fin m) (Fin r) ℝ) :
    (T₀ + t)⁻¹ • A * Matrix.diagonal s = (T₀ + t)⁻¹ • (A * Matrix.diagonal s) := Matrix.smul_mul _ _ _

theorem Trapped.bound {s : Fin r → ℝ} {μ R ε₀ T₀ : ℝ} {A B : ℝ → Matrix (Fin m) (Fin r) ℝ} (h : Trapped s μ R ε₀ T₀ A B) :
    (∀ t, 0 ≤ t → ∃ c : Matrix (Fin m) (Fin r) ℝ, nF c ≤ R ∧ nF ((T₀ + t)⁻¹ • A t - c) ≤ ε₀) ∧
    (∀ t, 0 ≤ t → ∃ c : Matrix (Fin m) (Fin r) ℝ, nF c ≤ R ∧ nF ((T₀ + t)⁻¹ • B t - c) ≤ ε₀) :=
  ⟨fun t ht => let ⟨c, h1, h2, _⟩ := h t ht; ⟨c, h1.1, h2⟩, fun t ht => let ⟨c, h1, _, h2⟩ := h t ht; ⟨c, h1.1, h2⟩⟩

/-- The speed of the moving projector. -/
theorem scaled_mul_lip {s : Fin r → ℝ} {s₁ : ℝ} (hs₁0 : 0 ≤ s₁) (hs₁ : ∀ i, |s i| ≤ s₁) {K₀ R ε₀ T₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hR : 0 ≤ R) (hε : ε₀ ≤ 1) (hT : 1 ≤ T₀) {A : ℝ → Matrix (Fin m) (Fin r) ℝ} (hA : LipC K₀ A)
    (hb : ∀ t, 0 ≤ t → ∃ c : Matrix (Fin m) (Fin r) ℝ, nF c ≤ R ∧ nF ((T₀ + t)⁻¹ • A t - c) ≤ ε₀)
    {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    nF ((T₀ + t')⁻¹ • A t' * Matrix.diagonal s - (T₀ + t)⁻¹ • A t * Matrix.diagonal s) ≤
      s₁ * (K₀ + R + 1) / (T₀ + t) * |t' - t| := by
  rw [← Matrix.sub_mul]
  refine (nF_mul_diag _ hs₁).trans ((mul_le_mul_of_nonneg_left (scaled_lip hK₀ hR hε hT hA hb ht ht') hs₁0).trans (le_of_eq ?_))
  ring

section AC

variable {s : Fin r → ℝ} {s₁ : ℝ} (hs₁0 : 0 ≤ s₁) (hs₁ : ∀ i, |s i| ≤ s₁) {K₀ R ε₀ T₀ μ : ℝ} (hK₀ : 0 ≤ K₀)
  (hR : 0 ≤ R) (hε : ε₀ ≤ 1) (hT : 1 ≤ T₀) (hμ : 0 < μ) {A : ℝ → Matrix (Fin m) (Fin r) ℝ} (hA : LipC K₀ A)
  (hb : ∀ t, 0 ≤ t → ∃ c : Matrix (Fin m) (Fin r) ℝ, nF c ≤ R ∧ nF ((T₀ + t)⁻¹ • A t - c) ≤ ε₀)
include hs₁0 hs₁ hK₀ hR hε hT hμ hA hb

theorem isAC_projectors : (∀ i j, IsAC fun t => Lp μ ((T₀ + t)⁻¹ • A t * Matrix.diagonal s) i j) ∧
    ∀ i j, IsAC fun t => Rp μ ((T₀ + t)⁻¹ • A t * Matrix.diagonal s) i j := by
  have hK := projK_nonneg r hμ
  have h1 : ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' → nF ((T₀ + t)⁻¹ • A t * Matrix.diagonal s - (T₀ + t')⁻¹ • A t' * Matrix.diagonal s) ≤
      s₁ * (K₀ + R + 1) * |t - t'| := fun t t' ht ht' => by
    refine (scaled_mul_lip hs₁0 hs₁ hK₀ hR hε hT hA hb ht' ht).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact div_le_self (by positivity) (by linarith)
  constructor
  · refine LipC.isAC (C := projK r μ * (s₁ * (K₀ + R + 1))) (by positivity) fun t t' ht ht' => ?_
    have h2 := mul_le_mul_of_nonneg_left (h1 t t' ht ht') hK
    rw [mul_assoc]
    exact (Lp_lipschitz hμ _ _).trans h2
  · refine LipC.isAC (C := projK r μ * (s₁ * (K₀ + R + 1))) (by positivity) fun t t' ht ht' => ?_
    have h2 := mul_le_mul_of_nonneg_left (h1 t t' ht ht') hK
    rw [mul_assoc]
    exact (Rp_lipschitz hμ _ _).trans h2

theorem isAC_outP {δ : ℝ → Matrix (Fin m) (Fin r) ℝ} (hδ : ∀ i j, IsAC fun t => δ t i j) (i : Fin m) (j : Fin r) :
    IsAC fun t => outP s μ T₀ A δ t i j := by
  obtain ⟨h1, h2⟩ := isAC_projectors hs₁0 hs₁ hK₀ hR hε hT hμ hA hb
  exact isAC_sub hδ (isAC_mul (isAC_mul h1 hδ) h2) i j

/-- The equation for the part outside the projector along the solutions, after division by the time. -/
theorem outP_deriv {t : ℝ} (ht : 0 < t) {δ : ℝ → Matrix (Fin m) (Fin r) ℝ} {δ' α : Matrix (Fin m) (Fin r) ℝ}
    (hδ : MD δ δ' t) (hα : δ t = (T₀ + t) • α)
    (hL : ∃ L', MD (fun τ => Lp μ ((T₀ + τ)⁻¹ • A τ * Matrix.diagonal s)) L' t)
    (hR' : ∃ R', MD (fun τ => Rp μ ((T₀ + τ)⁻¹ • A τ * Matrix.diagonal s)) R' t) :
    ∃ w', MD (outP s μ T₀ A δ) w' t ∧ nF w' ≤ nF (δ' - Pp μ ((T₀ + t)⁻¹ • A t * Matrix.diagonal s) δ') +
      2 * projB m r * (projK r μ * (s₁ * (K₀ + R + 1))) * nF α := by
  obtain ⟨L', hL⟩ := hL
  obtain ⟨R', hR'⟩ := hR'
  have h0 : 0 < T₀ + t := by linarith
  have hY : ∀ᶠ t' in 𝓝 t, nF ((T₀ + t')⁻¹ • A t' * Matrix.diagonal s - (T₀ + t)⁻¹ • A t * Matrix.diagonal s) ≤
      s₁ * (K₀ + R + 1) / (T₀ + t) * |t' - t| := by
    filter_upwards [lt_mem_nhds ht] with t' ht'
    exact scaled_mul_lip hs₁0 hs₁ hK₀ hR hε hT hA hb ht.le ht'.le
  obtain ⟨w', h1, h2⟩ := md_outside hμ (Y := fun τ => (T₀ + τ)⁻¹ • A τ * Matrix.diagonal s) hδ hL hR' (by positivity) hY
  refine ⟨w', h1, h2.trans (add_le_add le_rfl (le_of_eq ?_))⟩
  rw [hα, nF_smul, abs_of_pos h0]
  field_simp

end AC

end SchattenPDeepLinearCriticalExponents
