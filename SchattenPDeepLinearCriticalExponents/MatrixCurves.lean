/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import SchattenPDeepLinearCriticalExponents.LowState
public import SchattenPDeepLinearCriticalExponents.Curves
public import SchattenPDeepLinearCriticalExponents.Lemma9

/-!
# Curves of matrices

Entrywise derivatives of curves of matrices, the reduced early flow of a two-layer network, the
derivative of the part of a difference outside the range of the moving projector, and the Lipschitz
bound for a trapped solution divided by the time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {m n k r : ℕ}

/-- The matrix curve `Z` has the entrywise derivative `Z'` at the time `t`. -/
def MD (Z : ℝ → Matrix (Fin m) (Fin n) ℝ) (Z' : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun τ => Z τ i j) (Z' i j) t

theorem MD.mul {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {B : ℝ → Matrix (Fin k) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin k) ℝ}
    {B' : Matrix (Fin k) (Fin n) ℝ} {t : ℝ} (hA : MD A A' t) (hB : MD B B' t) :
    MD (fun τ => A τ * B τ) (A' * B t + A t * B') t := by
  intro i j
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (hA i l).mul (hB l j)
  refine h1.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  rfl

theorem MD.sub {A B : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' B' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ} (hA : MD A A' t)
    (hB : MD B B' t) : MD (fun τ => A τ - B τ) (A' - B') t := fun i j => (hA i j).sub (hB i j)

theorem MD.mul_const {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {A' : Matrix (Fin m) (Fin k) ℝ} {t : ℝ} (hA : MD A A' t)
    (D : Matrix (Fin k) (Fin n) ℝ) : MD (fun τ => A τ * D) (A' * D) t := by
  have h1 := hA.mul (B := fun _ => D) (B' := 0) fun i j => hasDerivAt_const _ _
  rwa [Matrix.mul_zero, add_zero] at h1

theorem MD.norm_le {Z : ℝ → Matrix (Fin m) (Fin n) ℝ} {Z' : Matrix (Fin m) (Fin n) ℝ} {t C : ℝ} (h : MD Z Z' t)
    (hC : ∀ᶠ t' in 𝓝 t, nF (Z t' - Z t) ≤ C * |t' - t|) : nF Z' ≤ C := by
  have h1 : Tendsto (fun t' => (t' - t)⁻¹ • (Z t' - Z t)) (𝓝[≠] t) (𝓝 Z') := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h2 := hasDerivAt_iff_tendsto_slope.1 (h i j)
    refine h2.congr fun t' => ?_
    rw [slope_def_module]; rfl
  have h3 : Continuous fun A : Matrix (Fin m) (Fin n) ℝ => nF A := Real.continuous_sqrt.comp (continuous_id.frob continuous_id)
  refine le_of_tendsto ((h3.tendsto Z').comp h1) ?_
  filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with t' ht' hne
  have h4 : 0 < |t' - t| := abs_pos.2 (sub_ne_zero.2 hne)
  change nF ((t' - t)⁻¹ • (Z t' - Z t)) ≤ C
  rw [nF_smul, abs_inv, inv_mul_le_iff₀ h4]
  linarith

/-- The curve is Lipschitz on `[0, ∞)` with constant `C` in the Frobenius norm. -/
def LipC (C : ℝ) (Z : ℝ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' → nF (Z t - Z t') ≤ C * |t - t'|

theorem LipC.isAC {C : ℝ} (hC : 0 ≤ C) {Z : ℝ → Matrix (Fin m) (Fin n) ℝ} (hZ : LipC C Z) (i : Fin m) (j : Fin n) :
    IsAC fun t => Z t i j := by
  intro T hT
  have h1 : LipschitzOnWith ⟨C, hC⟩ (fun t => Z t i j) (uIcc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [uIcc_of_le hT] at hx hy
    rw [Real.dist_eq, Real.dist_eq]
    exact (abs_entry_le_nF (Z x - Z y) i j).trans (hZ x y hx.1 hy.1)
  exact h1.absolutelyContinuousOnInterval

theorem ae_md {Z : ℝ → Matrix (Fin m) (Fin n) ℝ} (hZ : ∀ i j, IsAC fun t => Z t i j) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∃ Z', MD Z Z' t := by
  have h1 := fun i j => (hZ i j).ae_differentiableAt
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h1 i)] with t ht
  exact ⟨Matrix.of fun i j => deriv (fun τ => Z τ i j) t, fun i j => (ht i j).hasDerivAt⟩

theorem isAC_mul {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {B : ℝ → Matrix (Fin k) (Fin n) ℝ}
    (hA : ∀ i j, IsAC fun t => A t i j) (hB : ∀ i j, IsAC fun t => B t i j) (i : Fin m) (j : Fin n) :
    IsAC fun t => (A t * B t) i j := by
  simp only [Matrix.mul_apply]
  exact IsAC.sum _ fun l _ => (hA i l).mul (hB l j)

theorem isAC_sub {A B : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, IsAC fun t => A t i j)
    (hB : ∀ i j, IsAC fun t => B t i j) (i : Fin m) (j : Fin n) : IsAC fun t => (A t - B t) i j := by
  have := (hA i j).add (hB i j).neg
  simpa only [Matrix.sub_apply, sub_eq_add_neg] using this

theorem outside_algebra (δ δ' : Matrix (Fin m) (Fin r) ℝ) (L L' : Matrix (Fin m) (Fin m) ℝ)
    (R R' : Matrix (Fin r) (Fin r) ℝ) : δ' - ((L' * δ + L * δ') * R + L * δ * R') =
      (δ' - L * δ' * R) - (L' * δ * R + L * δ * R') := by
  rw [Matrix.add_mul]; abel

theorem outside_norm {δ δ' : Matrix (Fin m) (Fin r) ℝ} {L L' : Matrix (Fin m) (Fin m) ℝ}
    {R R' : Matrix (Fin r) (Fin r) ℝ} {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hL : nF L ≤ B) (hR : nF R ≤ B) (hL' : nF L' ≤ K)
    (hR' : nF R' ≤ K) : nF (δ' - ((L' * δ + L * δ') * R + L * δ * R')) ≤ nF (δ' - L * δ' * R) + 2 * B * K * nF δ := by
  have hd := nF_nonneg δ
  have h2 : nF (L' * δ * R) ≤ K * nF δ * B :=
    (nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans (mul_le_mul_of_nonneg_right hL' hd)) hR (nF_nonneg _) (by positivity))
  have h3 : nF (L * δ * R') ≤ B * nF δ * K :=
    (nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans (mul_le_mul_of_nonneg_right hL hd)) hR' (nF_nonneg _) (by positivity))
  rw [outside_algebra]
  have h4 := nF_sub (δ' - L * δ' * R) (L' * δ * R + L * δ * R')
  have h5 := nF_add (L' * δ * R) (L * δ * R')
  linarith

theorem MD.Lp_le {μ : ℝ} (hμ : 0 < μ) {Y : ℝ → Matrix (Fin m) (Fin r) ℝ} {L' : Matrix (Fin m) (Fin m) ℝ} {t Cy : ℝ}
    (hL : MD (fun τ => Lp μ (Y τ)) L' t) (hY : ∀ᶠ t' in 𝓝 t, nF (Y t' - Y t) ≤ Cy * |t' - t|) :
    nF L' ≤ projK r μ * Cy := by
  refine hL.norm_le (hY.mono fun t' h => ?_)
  have h1 := Lp_lipschitz hμ (Y t') (Y t)
  have h2 := mul_le_mul_of_nonneg_left h (projK_nonneg r hμ)
  rw [mul_assoc]
  exact h1.trans h2

theorem MD.Rp_le {μ : ℝ} (hμ : 0 < μ) {Y : ℝ → Matrix (Fin m) (Fin r) ℝ} {R' : Matrix (Fin r) (Fin r) ℝ} {t Cy : ℝ}
    (hR : MD (fun τ => Rp μ (Y τ)) R' t) (hY : ∀ᶠ t' in 𝓝 t, nF (Y t' - Y t) ≤ Cy * |t' - t|) :
    nF R' ≤ projK r μ * Cy := by
  refine hR.norm_le (hY.mono fun t' h => ?_)
  have h1 := Rp_lipschitz hμ (Y t') (Y t)
  have h2 := mul_le_mul_of_nonneg_left h (projK_nonneg r hμ)
  rw [mul_assoc]
  exact h1.trans h2

/-- The equation for the part outside the range of the projector, which is the equation for `y` in the proof of Lemma 7. -/
theorem md_outside {μ : ℝ} (hμ : 0 < μ) {Y δ : ℝ → Matrix (Fin m) (Fin r) ℝ} {δ' : Matrix (Fin m) (Fin r) ℝ}
    {L' : Matrix (Fin m) (Fin m) ℝ} {R' : Matrix (Fin r) (Fin r) ℝ} {t Cy : ℝ} (hδ : MD δ δ' t)
    (hL : MD (fun τ => Lp μ (Y τ)) L' t) (hR : MD (fun τ => Rp μ (Y τ)) R' t) (hCy : 0 ≤ Cy)
    (hY : ∀ᶠ t' in 𝓝 t, nF (Y t' - Y t) ≤ Cy * |t' - t|) :
    ∃ w', MD (fun τ => δ τ - Pp μ (Y τ) (δ τ)) w' t ∧
      nF w' ≤ nF (δ' - Pp μ (Y t) δ') + 2 * projB m r * (projK r μ * Cy) * nF (δ t) :=
  ⟨_, hδ.sub ((hL.mul hδ).mul hR), outside_norm (projB_pos m r).le (mul_nonneg (projK_nonneg r hμ) hCy) (nF_Lp _ _)
    (nF_Rp _ _) (hL.Lp_le hμ hY) (hR.Rp_le hμ hY)⟩

theorem sdir_smul {p : ℝ≥0} (hp : 1 < p) {c : ℝ} (hc : 0 < c) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) :
    sdir p (c • G) = sdir p G := by
  have h1 := sdir_spec (coe_gt hp) G
  refine (eq_sdir (coe_gt hp) ENNReal.coe_ne_top (smul_ne_zero hc.ne' hG) h1.1 ?_).symm
  rw [dnorm_smul (coe_gt hp) hc.le, frob_smul_left, h1.2]

/-- The reduced early flow (5.1) of a two-layer network: `A` and `B` are Lipschitz on `[0, ∞)` with
constant `K₀`, and at almost every time `A' = Φ_p(B diag(s))` if `B diag(s) ≠ 0`, and `B' = Φ_p(A
diag(s))` if `A diag(s) ≠ 0`. It is used for `A = W₂ᵀ U` and `B = W₁ V`. -/
structure Reduced (p : ℝ≥0) (s : Fin r → ℝ) (K₀ : ℝ) (A B : ℝ → Matrix (Fin m) (Fin r) ℝ) : Prop where
  lipA : LipC K₀ A
  lipB : LipC K₀ B
  deriv : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
    (B t * Matrix.diagonal s ≠ 0 → MD A (sdir p (B t * Matrix.diagonal s)) t) ∧
    (A t * Matrix.diagonal s ≠ 0 → MD B (sdir p (A t * Matrix.diagonal s)) t)

/-- After division by the time `T₀ + t`, both components of the solution stay within `ε₀` of one state of
lower rank, which may depend on the time `t ≥ 0`. -/
def Trapped (s : Fin r → ℝ) (μ R ε₀ T₀ : ℝ) (A B : ℝ → Matrix (Fin m) (Fin r) ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∃ c, LowState s μ R c ∧ nF ((T₀ + t)⁻¹ • A t - c) ≤ ε₀ ∧ nF ((T₀ + t)⁻¹ • B t - c) ≤ ε₀

theorem scaled_lip {K₀ R ε₀ T₀ : ℝ} (hK₀ : 0 ≤ K₀) (hR : 0 ≤ R) (hε : ε₀ ≤ 1) (hT : 1 ≤ T₀) {A : ℝ → Matrix (Fin m) (Fin r) ℝ}
    (hA : LipC K₀ A) (hb : ∀ t, 0 ≤ t → ∃ c : Matrix (Fin m) (Fin r) ℝ, nF c ≤ R ∧ nF ((T₀ + t)⁻¹ • A t - c) ≤ ε₀)
    {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    nF ((T₀ + t')⁻¹ • A t' - (T₀ + t)⁻¹ • A t) ≤ (K₀ + R + 1) / (T₀ + t) * |t' - t| := by
  have h0 : 0 < T₀ + t := by linarith
  have h0' : 0 < T₀ + t' := by linarith
  obtain ⟨c, hc, hc'⟩ := hb t' ht'
  have h1 : nF ((T₀ + t')⁻¹ • A t') ≤ R + 1 := by
    have := nF_add ((T₀ + t')⁻¹ • A t' - c) c
    rw [sub_add_cancel] at this; linarith
  have h2 : (T₀ + t')⁻¹ • A t' - (T₀ + t)⁻¹ • A t = (T₀ + t)⁻¹ • (A t' - A t) +
      ((t - t') / (T₀ + t)) • ((T₀ + t')⁻¹ • A t') := by
    have h3 : (T₀ + t')⁻¹ = (T₀ + t)⁻¹ + (t - t') / (T₀ + t) * (T₀ + t')⁻¹ := by field_simp; ring
    rw [smul_sub, smul_smul]
    conv_lhs => rw [h3, add_smul]
    abel
  rw [h2]
  refine (nF_add _ _).trans ?_
  rw [nF_smul, nF_smul ((t - t') / (T₀ + t)), abs_of_pos (inv_pos.2 h0), abs_div, abs_of_pos h0, abs_sub_comm t t']
  have h4 := mul_le_mul_of_nonneg_left (hA t' t ht' ht) (inv_nonneg.2 h0.le)
  have h5 := mul_le_mul_of_nonneg_left h1 (div_nonneg (abs_nonneg (t' - t)) h0.le)
  calc _ ≤ (T₀ + t)⁻¹ * (K₀ * |t' - t|) + |t' - t| / (T₀ + t) * (R + 1) := add_le_add h4 h5
    _ = _ := by field_simp; ring

end SchattenPDeepLinearCriticalExponents
