/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SchattenPDeepLinearCriticalExponents.DiagEarly

/-!
# The scalar equation of the rank-one family

Theorem C4(iv) of the written proof: the equations of the two coefficients of the rank-one family,
for `s_1 > s_2 > 0` and positive initial values, solved by arc length on the curve where one
coefficient is a multiple of a power of the other, and the bounds for their quotient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

/-- The scalar solution is the inverse of the arc length of the curve `η = C ξ ^ a`. -/
theorem exists_arc {a C ξ₀ : ℝ} (ha : 1 < a) (hC : 0 < C) (hξ : 0 < ξ₀) : ∃ ξ : ℝ → ℝ, ξ 0 = ξ₀ ∧
    (∀ t, 0 ≤ t → 0 < ξ t) ∧ ∀ t, HasDerivAt ξ (√(1 + (a * C * |ξ t| ^ (a - 1)) ^ 2))⁻¹ t := by
  set f : ℝ → ℝ := fun x => √(1 + (a * C * |x| ^ (a - 1)) ^ 2) with hf
  have hfc : Continuous f := by
    have h1 : Continuous fun x : ℝ => |x| ^ (a - 1) := continuous_abs.rpow_const fun x => Or.inr (by linarith)
    exact Real.continuous_sqrt.comp (continuous_const.add ((continuous_const.mul h1).pow 2))
  have hf1 : ∀ x, 1 ≤ f x := fun x => by
    rw [hf]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (a * C * |x| ^ (a - 1))])
  set T : ℝ → ℝ := fun x => ∫ u in ξ₀..x, f u with hT
  have hTd : ∀ x, HasDerivAt T (f x) x := fun x => intervalIntegral.integral_hasDerivAt_right
    (hfc.intervalIntegrable _ _) (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun x => (hTd x).continuousAt
  have hgrow : ∀ x y, x ≤ y → y - x ≤ T y - T x := by
    intro x y hxy
    have h1 : T y - T x = ∫ u in x..y, f u := by
      rw [hT]; exact intervalIntegral.integral_interval_sub_left (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)
    rw [h1]
    have h2 : ∫ _ in x..y, (1 : ℝ) = y - x := by simp
    rw [← h2]
    exact intervalIntegral.integral_mono_on hxy (by simp) (hfc.intervalIntegrable _ _) fun u _ => hf1 u
  have hTm : StrictMono T := fun x y hxy => by linarith [hgrow x y hxy.le]
  have h0 : T ξ₀ = 0 := intervalIntegral.integral_same
  have hsurj : Function.Surjective T := by
    refine hTc.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-ξ₀) tendsto_id)
      filter_upwards [eventually_ge_atTop ξ₀] with x hx
      have := hgrow ξ₀ x hx
      simp only [id]; linarith
    · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (-ξ₀) tendsto_id)
      filter_upwards [eventually_le_atBot ξ₀] with x hx
      have := hgrow x ξ₀ hx
      simp only [id]; linarith
  set E := hTm.orderIsoOfSurjective T hsurj with hE
  have hE1 : ∀ t, T (E.symm t) = t := fun t => E.apply_symm_apply t
  have hE0 : E.symm 0 = ξ₀ := by rw [OrderIso.symm_apply_eq]; exact h0.symm
  refine ⟨E.symm, hE0, fun t ht => ?_, fun t => ?_⟩
  · have := E.symm.monotone ht
    rw [hE0] at this; exact hξ.trans_le this
  · exact HasDerivAt.of_local_left_inverse E.symm.continuous.continuousAt (hTd _)
      (zero_lt_one.trans_le (hf1 _)).ne' (Eventually.of_forall hE1)

/-- The scalar solution of Theorem C4(iv). -/
theorem two_mode_scalar {s₁ s₂ ξ₀ η₀ : ℝ} (hs₂ : 0 < s₂) (hs : s₂ < s₁) (hξ : 0 < ξ₀) (hη : 0 < η₀) {a : ℝ}
    (ha : a = s₁ / s₂) : ∃ (ξ η : ℝ → ℝ) (C : ℝ), ξ 0 = ξ₀ ∧ η 0 = η₀ ∧ 0 < C ∧ ∀ t, 0 ≤ t →
      0 < ξ t ∧ 0 < η t ∧ η t = C * ξ t ^ a ∧ η t / ξ t = C * ξ t ^ (a - 1) ∧
      HasDerivAt ξ ((√((s₂ * ξ t) ^ 2 + (s₁ * η t) ^ 2))⁻¹ * (s₂ * ξ t)) t ∧
      HasDerivAt η ((√((s₂ * ξ t) ^ 2 + (s₁ * η t) ^ 2))⁻¹ * (s₁ * η t)) t ∧
      ∀ κ : ℝ, η t / ξ t ≤ κ → C * (ξ₀ + t / √(1 + (κ * a) ^ 2)) ^ (a - 1) ≤ η t / ξ t ∧
          η t / ξ t ≤ C * (ξ₀ + t) ^ (a - 1) := by
  have ha1 : 1 < a := by rw [ha, one_lt_div hs₂]; exact hs
  have hC : 0 < η₀ / ξ₀ ^ a := by positivity
  set C := η₀ / ξ₀ ^ a with hCdef
  obtain ⟨ξ, h0, hpos, hd⟩ := exists_arc ha1 hC hξ
  have hratio : ∀ t, 0 ≤ t → C * ξ t ^ a / ξ t = C * ξ t ^ (a - 1) := fun t ht => by
    rw [Real.rpow_sub_one (hpos t ht).ne']; ring
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hmono : MonotoneOn ξ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hξc.continuousOn (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t _ => ?_
    rw [(hd t).deriv]; positivity
  refine ⟨ξ, fun t => C * ξ t ^ a, C, h0, ?_, hC, fun t ht => ?_⟩
  · simp only [h0, hCdef]; field_simp
  have hx := hpos t ht
  have hη' : 0 < C * ξ t ^ a := by positivity
  have hrel : (√((s₂ * ξ t) ^ 2 + (s₁ * (C * ξ t ^ a)) ^ 2))⁻¹ * (s₂ * ξ t) = (√(1 + (a * C * |ξ t| ^ (a - 1)) ^ 2))⁻¹ := by
    have h1 : (s₂ * ξ t) ^ 2 + (s₁ * (C * ξ t ^ a)) ^ 2 = (s₂ * ξ t) ^ 2 * (1 + (a * C * |ξ t| ^ (a - 1)) ^ 2) := by
      rw [abs_of_pos hx, Real.rpow_sub_one hx.ne', ha]; field_simp
    rw [h1, Real.sqrt_mul (sq_nonneg (s₂ * ξ t)) _, Real.sqrt_sq (by positivity)]
    field_simp
  have hd1 : HasDerivAt ξ ((√((s₂ * ξ t) ^ 2 + (s₁ * (C * ξ t ^ a)) ^ 2))⁻¹ * (s₂ * ξ t)) t := by rw [hrel]; exact hd t
  refine ⟨hx, hη', rfl, hratio t ht, hd1, ?_, fun κ hκ => ?_⟩
  · have h2 := (hd1.rpow_const (p := a) (Or.inl hx.ne')).const_mul C
    refine h2.congr_deriv ?_
    rw [Real.rpow_sub_one hx.ne', ha]; field_simp
  · rw [hratio t ht] at hκ ⊢
    have hab : 0 ≤ a - 1 := by linarith
    have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
    constructor
    · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hab) hC.le
      have h3 := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv (f := ξ) hξc.continuousOn
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (C := (√(1 + (κ * a) ^ 2))⁻¹) (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hd u).deriv]
          refine inv_anti₀ (by positivity) (Real.sqrt_le_sqrt ?_)
          have hu0 := hpos u hu.1.le
          have h4 : ξ u ^ (a - 1) ≤ ξ t ^ (a - 1) := Real.rpow_le_rpow hu0.le (hmono hu.1.le ht hu.2.le) hab
          rw [abs_of_pos hu0]
          have h5 : a * C * ξ u ^ (a - 1) ≤ κ * a := by
            have := mul_le_mul_of_nonneg_left h4 hC.le
            nlinarith
          have h6 : 0 ≤ a * C * ξ u ^ (a - 1) := by positivity
          nlinarith) 0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
      rw [h0, sub_zero] at h3
      rw [div_eq_inv_mul]; linarith
    · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le ?_ hab) hC.le
      have h3 := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le (f := ξ) hξc.continuousOn
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (C := 1) (fun u _ => by
          rw [(hd u).deriv]
          exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (a * C * |ξ u| ^ (a - 1))]))) 0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
      rw [h0] at h3; linarith

end

end SchattenPDeepLinearCriticalExponents
