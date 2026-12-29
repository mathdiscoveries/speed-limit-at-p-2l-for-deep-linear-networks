/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import SchattenPDeepLinearCriticalExponents.GapProjector

/-!
# Scalar inequalities for the strong monotonicity

For `0 < e < 1` the power `x ^ e` is strongly monotone on `[0, ε]`, with a constant `e / ε ^ (1 -
e)` that grows without bound as `ε` tends to zero. For `p > 2` this applies to the exponent `e =
1/(p-1)` of the steepest direction.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

theorem small_one {μ e a : ℝ} (hμ : 0 < μ) (he : e ≤ μ / 2) (ha : 0 ≤ a) (h : a ≤ e ∨ μ ≤ a) :
    (a ≤ e ∧ smallPart 1 μ a = a) ∨ (μ ≤ a ∧ smallPart 1 μ a = 0) := by
  rcases h with h | h
  · exact Or.inl ⟨h, by rw [smallPart_eq, cut_low hμ (h.trans he), Real.rpow_one]; ring⟩
  · exact Or.inr ⟨h, by rw [smallPart_eq, cut_high hμ h, Real.rpow_one]; ring⟩

/-- The concave power behind (5.3). -/
theorem small_monotone {e ε a b : ℝ} (he : 0 < e) (he1 : e < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (haε : a ≤ ε) (hbε : b ≤ ε) :
    (a - b) ^ 2 ≤ ε ^ (1 - e) / e * ((a - b) * (a ^ e - b ^ e)) := by
  wlog hab : b ≤ a generalizing a b
  · have := this hb ha hbε haε (le_of_not_ge hab)
    calc (a - b) ^ 2 = (b - a) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  rcases ha.eq_or_lt with h0 | h0
  · have hb0 : b = 0 := le_antisymm (hab.trans h0.symm.le) hb
    rw [hb0, ← h0]; simp
  have h1 : (1 + (b / a - 1)) ^ e ≤ 1 + e * (b / a - 1) :=
    rpow_one_add_le_one_add_mul_self (by have := div_nonneg hb h0.le; linarith) he.le he1.le
  rw [add_sub_cancel, Real.div_rpow hb h0.le] at h1
  have hae : 0 < a ^ e := Real.rpow_pos_of_pos h0 _
  have h2 : e * (a ^ e / a) * (a - b) ≤ a ^ e - b ^ e := by
    have h3 := mul_le_mul_of_nonneg_left h1 hae.le
    have h4 : a ^ e * (b ^ e / a ^ e) = b ^ e := by field_simp
    have h5 : a ^ e * (1 + e * (b / a - 1)) = a ^ e - e * (a ^ e / a) * (a - b) := by field_simp; ring
    rw [h4, h5] at h3
    linarith
  have h6 : 1 ≤ ε ^ (1 - e) * (a ^ e / a) := by
    have h7 : a ^ (1 - e) ≤ ε ^ (1 - e) := Real.rpow_le_rpow h0.le haε (by linarith)
    have h8 : a ^ (1 - e) * (a ^ e / a) = 1 := by
      rw [mul_div_assoc', ← Real.rpow_add h0, sub_add_cancel, Real.rpow_one, div_self h0.ne']
    refine h8.symm.le.trans ?_
    exact mul_le_mul_of_nonneg_right h7 (div_nonneg hae.le h0.le)
  have h9 : 0 ≤ a - b := sub_nonneg.2 hab
  have hε : 0 ≤ ε ^ (1 - e) := Real.rpow_nonneg (h0.le.trans haε) _
  calc (a - b) ^ 2 ≤ ε ^ (1 - e) * (a ^ e / a) * (a - b) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h6
    _ = ε ^ (1 - e) / e * ((a - b) * (e * (a ^ e / a) * (a - b))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h9) (div_nonneg hε he.le)

theorem small_self {e ε a : ℝ} (he : 0 < e) (he1 : e < 1) (ha : 0 ≤ a) (haε : a ≤ ε) :
    a ≤ ε ^ (1 - e) / e * a ^ e := by
  have h := small_monotone he he1 ha le_rfl haε (ha.trans haε)
  rw [sub_zero, Real.zero_rpow he.ne', sub_zero] at h
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow he.ne', mul_zero]
  · have h1 : a * a ≤ a * (ε ^ (1 - e) / e * a ^ e) := by nlinarith
    exact le_of_mul_le_mul_left h1 h0

/-- The three scalar inequalities behind (5.3). -/
theorem small_scalar {μ e ε : ℝ} (hμ : 0 < μ) (he : 0 < e) (he1 : e < 1) (hε : 0 ≤ ε) (hεμ : ε ≤ μ / 2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ ε ∨ μ ≤ a) (hb' : b ≤ ε ∨ μ ≤ b) :
    (smallPart 1 μ a - smallPart 1 μ b) * (smallPart 1 μ a - smallPart 1 μ b) ≤
      ε ^ (1 - e) / e * ((a - b) * (a ^ e - b ^ e)) + 4 * ε ^ 2 / μ ^ 2 * ((a - b) * (a - b)) ∧
    (smallPart 1 μ a + smallPart 1 μ b) * (smallPart 1 μ a + smallPart 1 μ b) ≤
      ε ^ (1 - e) / e * ((a + b) * (a ^ e + b ^ e)) + 4 * ε ^ 2 / μ ^ 2 * ((a + b) * (a + b)) ∧
    smallPart 1 μ a * smallPart 1 μ a ≤ ε ^ (1 - e) / e * (a * a ^ e) + 4 * ε ^ 2 / μ ^ 2 * (a * a) := by
  have hκ : 0 ≤ ε ^ (1 - e) / e := div_nonneg (Real.rpow_nonneg hε _) he.le
  have hτ : 0 ≤ 4 * ε ^ 2 / μ ^ 2 := by positivity
  have hae : 0 ≤ a ^ e := Real.rpow_nonneg ha _
  have hbe : 0 ≤ b ^ e := Real.rpow_nonneg hb _
  have hm : 0 ≤ (a - b) * (a ^ e - b ^ e) := by
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (Real.rpow_le_rpow ha h he.le))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.rpow_le_rpow hb h he.le))
  have p1 := mul_nonneg hκ hm
  have p2 := mul_nonneg hκ (mul_nonneg (add_nonneg ha hb) (add_nonneg hae hbe))
  have p3 := mul_nonneg hκ (mul_nonneg ha hae)
  have q1 := mul_nonneg hτ (mul_self_nonneg (a - b))
  have q2 := mul_nonneg hτ (mul_self_nonneg (a + b))
  have q3 := mul_nonneg hτ (mul_self_nonneg a)
  have mixed : ∀ x z : ℝ, 0 ≤ x → x ≤ ε → μ / 2 ≤ |z| → x * x ≤ 4 * ε ^ 2 / μ ^ 2 * (z * z) := fun x z hx hxε hz => by
    have h1 : x * x ≤ ε ^ 2 := by nlinarith
    have h2 : (μ / 2) ^ 2 ≤ z * z := by rw [← abs_mul_abs_self]; nlinarith
    calc x * x ≤ ε ^ 2 := h1
      _ = 4 * ε ^ 2 / μ ^ 2 * (μ / 2) ^ 2 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hτ
  rcases small_one hμ hεμ ha ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases small_one hμ hεμ hb hb' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h2, h4]
  · have s1 := small_monotone he he1 ha hb h1 h3
    have s2 := small_self he he1 ha h1
    have s3 := small_self he he1 hb h3
    have s4 := mul_le_mul_of_nonneg_left s2 ha
    have s5 := mul_le_mul_of_nonneg_left (add_le_add s2 s3) (add_nonneg ha hb)
    refine ⟨by linarith, by linarith, by linarith⟩
  · have s4 := mul_le_mul_of_nonneg_left (small_self he he1 ha h1) ha
    have r1 := mixed a (a - b) ha h1 (by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
    have r2 := mixed a (a + b) ha h1 (le_trans (by linarith) (le_abs_self _))
    refine ⟨by linarith, by linarith, by linarith⟩
  · have r1 := mixed b (a - b) hb h3 (le_trans (by linarith) (le_abs_self _))
    have r2 := mixed b (a + b) hb h3 (le_trans (by linarith) (le_abs_self _))
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, by linarith⟩


end SchattenPDeepLinearCriticalExponents
