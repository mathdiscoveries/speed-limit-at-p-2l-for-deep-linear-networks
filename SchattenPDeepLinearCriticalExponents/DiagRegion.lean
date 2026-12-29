/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.DiagEarly

/-!
# The invariant region of diagonal starts

The scalar argument of Theorem C4(iii) of the written proof: if one entry of every layer moves
almost at speed one and the others slowly, as long as the first dominates, then after division by
the time the entries converge to `1` and `0`. The constants exist if `p - 1 < L - 1`, that is, `p <
L`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

theorem IsAC.continuousOn_Ici {f : ℝ → ℝ} (hf : IsAC f) : ContinuousOn f (Ici 0) := by
  intro t ht
  have h1 := hf.continuousOn le_rfl (show (0 : ℝ) ≤ t + 1 by linarith [mem_Ici.1 ht]) t ⟨ht, by linarith⟩
  refine h1.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t < t + 1 by linarith))]
    with x hx hx' using ⟨hx, le_of_lt hx'⟩

/-- The constants of the invariant region of Theorem C4(iii); for its use `n = L - 1`. -/
theorem region_constants {p : ℝ} {n : ℕ} (hp : 1 < p) (hn : p - 1 < n) (C : ℝ) (hC : 0 ≤ C) (r : ℕ) :
    ∃ (δ : ℝ) (B : ℝ → ℝ), 0 < δ ∧ δ ≤ 1 ∧ (∀ η, 0 ≤ η → (1 + r * (C * (2 * η) ^ n) ^ (p / (p - 1))) ^ (-(1 / p)) = B η) ∧
      (∀ η, 0 ≤ η → η ≤ δ → (C * (2 * η) ^ n) ^ (1 / (p - 1)) ≤ η / 2 ∧ 3 / 4 ≤ B η) ∧
      ∀ e : ℝ, 0 < e → ∃ η₀ > 0, ∀ η, 0 ≤ η → η ≤ η₀ → 1 - e ≤ B η := by
  have hp1 : 0 < p - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn0' : n ≠ 0 := by rintro rfl; simp at hn0
  set B : ℝ → ℝ := fun η => (1 + r * (C * (2 * |η|) ^ n) ^ (p / (p - 1))) ^ (-(1 / p)) with hB
  have hBc : ContinuousAt B 0 := by
    have h1 : ContinuousAt (fun η : ℝ => 1 + r * (C * (2 * |η|) ^ n) ^ (p / (p - 1))) 0 := by
      have h2 : ContinuousAt (fun η : ℝ => C * (2 * |η|) ^ n) 0 := by fun_prop
      exact continuousAt_const.add (continuousAt_const.mul (h2.rpow_const (Or.inr (by positivity))))
    exact h1.rpow_const (Or.inl (by positivity))
  have hB0 : B 0 = 1 := by
    simp only [hB, abs_zero, mul_zero, zero_pow hn0', Real.zero_rpow (div_pos (by linarith : (0:ℝ) < p) hp1).ne', add_zero, Real.one_rpow]
  have hBe : ∀ e : ℝ, 0 < e → ∃ η₀ > 0, ∀ η, 0 ≤ η → η ≤ η₀ → 1 - e ≤ B η := by
    intro e he
    obtain ⟨d, hd, h3⟩ := Metric.continuousAt_iff.1 hBc e he
    refine ⟨d / 2, by positivity, fun η h0 h1 => ?_⟩
    have h4 := h3 (x := η) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith)
    rw [hB0, Real.dist_eq] at h4
    linarith [(abs_lt.1 h4).1]
  set α : ℝ := n / (p - 1) with hα
  have hα1 : 0 < α - 1 := by rw [hα, sub_pos, lt_div_iff₀ hp1]; linarith
  have hA : ContinuousAt (fun η : ℝ => (C * 2 ^ n) ^ (1 / (p - 1)) * |η| ^ (α - 1)) 0 := by
    have h2 : ContinuousAt (fun η : ℝ => |η|) 0 := by fun_prop
    exact continuousAt_const.mul (h2.rpow_const (Or.inr hα1.le))
  obtain ⟨d, hd, h3⟩ := Metric.continuousAt_iff.1 hA (1 / 2) (by norm_num)
  obtain ⟨d', hd', h4⟩ := hBe (1 / 4) (by norm_num)
  refine ⟨min (min (d / 2) d') 1, B, by positivity, min_le_right _ _, fun η h0 => by simp only [hB, abs_of_nonneg h0], ?_, hBe⟩
  intro η h0 h1
  have h5 : η ≤ d / 2 := h1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h6 : η ≤ d' := h1.trans ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨?_, by linarith [h4 η h0 h6]⟩
  rcases h0.eq_or_lt with h0' | h0'
  · rw [← h0', mul_zero, zero_pow hn0', mul_zero, Real.zero_rpow (one_div_pos.2 hp1).ne']; simp
  have h7 := h3 (x := η) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith)
  rw [abs_zero, Real.zero_rpow hα1.ne', mul_zero, Real.dist_eq, sub_zero, abs_of_nonneg h0] at h7
  have h8 := (abs_lt.1 h7).2
  have h9 : (C * (2 * η) ^ n) ^ (1 / (p - 1)) = (C * 2 ^ n) ^ (1 / (p - 1)) * η ^ (α - 1) * η := by
    rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0, Real.rpow_sub_one h0'.ne', div_mul_cancel₀ _ h0'.ne', hα]
    congr 1; ring
  rw [h9]
  nlinarith

/-- The limit in Theorem C4(iii), for a start strictly inside the region of the written proof. -/
theorem region_flow {v : ℝ → Fin L → Fin r → ℝ} {j : Fin r} {δ : ℝ} {B : ℝ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hBδ : 3 / 4 ≤ B δ) (hB : ∀ e : ℝ, 0 < e → ∃ η₀ > 0, ∀ η, 0 ≤ η → η ≤ η₀ → 1 - e ≤ B η)
    (hac : ∀ l i, IsAC fun t => v t l i)
    (hrate : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ η, 0 ≤ η → η ≤ δ → (∀ l, (1 + t) / 2 ≤ v t l j) →
      (∀ l i, i ≠ j → |v t l i| ≤ η * (1 + t)) → ∀ l, (∀ i, i ≠ j → |deriv (fun τ => v τ l i) t| ≤ η / 2) ∧
        B η ≤ deriv (fun τ => v τ l j) t ∧ deriv (fun τ => v τ l j) t ≤ 1)
    (h0 : ∀ l, 1 / 2 < v 0 l j ∧ v 0 l j < 1) (h0' : ∀ l i, i ≠ j → |v 0 l i| < δ) :
    ∀ l i, Tendsto (fun t => t⁻¹ * v t l i) atTop (𝓝 ((Pi.single j 1 : Fin r → ℝ) i)) := by
  have hreg : ∀ t, 0 ≤ t → ∀ k : Fin L × Fin r, (if k.2 = j then (1 + t) / 2 - v t k.1 j else |v t k.1 k.2| - δ * (1 + t)) < 0 := by
    refine bootstrap (φ := fun (k : Fin L × Fin r) t => if k.2 = j then (1 + t) / 2 - v t k.1 j else |v t k.1 k.2| - δ * (1 + t)) ?_ ?_
    · rintro ⟨l, i⟩
      by_cases hi : i = j
      · simp only [hi, ite_true]
        exact ContinuousOn.sub (by fun_prop) (hac l j).continuousOn_Ici
      · simp only [hi, ite_false]
        exact (hac l i).continuousOn_Ici.abs.sub (by fun_prop)
    · intro t ht hh
      have h1 : ∀ᵐ τ ∂(volume.restrict (Ici (0 : ℝ))), τ ∈ Ioo 0 t → ∀ l, (∀ i, i ≠ j → |deriv (fun τ => v τ l i) τ| ≤ δ / 2) ∧
          B δ ≤ deriv (fun τ => v τ l j) τ := by
        filter_upwards [hrate] with τ h2 h3 l
        have h4 := h2 δ hδ.le le_rfl (fun l => ?_) (fun l i hi => ?_) l
        · exact ⟨h4.1, h4.2.1⟩
        · have := hh τ ⟨h3.1.le, h3.2⟩ (l, j)
          simp only [ite_true] at this; linarith
        · have := hh τ ⟨h3.1.le, h3.2⟩ (l, i)
          simp only [hi, ite_false] at this; linarith
      rintro ⟨l, i⟩
      by_cases hi : i = j
      · simp only [hi, ite_true]
        have := (hac l j).sub_ge le_rfl ht (c := B δ) (by filter_upwards [h1] with τ h2 h3 using (h2 h3 l).2)
        nlinarith [(h0 l).1]
      · simp only [hi, ite_false]
        have h5 := (hac l i).sub_ge le_rfl ht (c := -(δ / 2)) (by
          filter_upwards [h1] with τ h2 h3 using (abs_le.1 ((h2 h3 l).1 i hi)).1)
        have h6 := (hac l i).sub_le le_rfl ht (c := δ / 2) (by
          filter_upwards [h1] with τ h2 h3 using (abs_le.1 ((h2 h3 l).1 i hi)).2)
        have h7 := abs_lt.1 (h0' l i hi)
        have h8 : 0 ≤ δ * t := by positivity
        rw [sub_neg, abs_lt]
        constructor <;> nlinarith
  have hj : ∀ t, 0 ≤ t → ∀ l, (1 + t) / 2 ≤ v t l j := fun t ht l => by
    have := hreg t ht (l, j); simp only [ite_true] at this; linarith
  have hd : ∀ t, 0 ≤ t → ∀ l i, i ≠ j → |v t l i| ≤ δ * (1 + t) := fun t ht l i hi => by
    have := hreg t ht (l, i); simp only [hi, ite_false] at this; linarith
  have hstep : ∀ n : ℕ, ∃ t₁, 0 ≤ t₁ ∧ ∀ t, t₁ ≤ t → ∀ l i, i ≠ j → |v t l i| ≤ (3 / 4) ^ n * δ * (1 + t) := by
    intro n
    induction n with
    | zero => exact ⟨0, le_rfl, fun t ht l i hi => by simpa using hd t ht l i hi⟩
    | succ n ih =>
      obtain ⟨t₁, ht₁, h1⟩ := ih
      set η := (3 / 4 : ℝ) ^ n * δ with hη
      have hη0 : 0 ≤ η := by positivity
      have hηδ : η ≤ δ := by
        have : (3 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      refine ⟨1 + 2 * t₁, by linarith, fun t ht l i hi => ?_⟩
      have h2 : ∀ᵐ τ ∂(volume.restrict (Ici (0 : ℝ))), τ ∈ Ioo t₁ t → |deriv (fun τ => v τ l i) τ| ≤ η / 2 := by
        filter_upwards [hrate] with τ h2 h3
        exact (h2 η hη0 hηδ (hj τ (ht₁.trans h3.1.le)) (h1 τ h3.1.le) l).1 i hi
      have h5 := (hac l i).sub_ge ht₁ (by linarith : t₁ ≤ t) (c := -(η / 2)) (by
          filter_upwards [h2] with τ h2 h3 using (abs_le.1 (h2 h3)).1)
      have h6 := (hac l i).sub_le ht₁ (by linarith : t₁ ≤ t) (c := η / 2) (by
          filter_upwards [h2] with τ h2 h3 using (abs_le.1 (h2 h3)).2)
      have h7 := abs_le.1 (h1 t₁ le_rfl l i hi)
      have h8 : 0 ≤ η * (t - (1 + 2 * t₁)) := mul_nonneg hη0 (by linarith)
      have h9 : (3 / 4 : ℝ) ^ (n + 1) * δ = 3 / 4 * η := by rw [hη, pow_succ]; ring
      rw [h9, abs_le]
      constructor <;> nlinarith
  have hsmall : ∀ e : ℝ, 0 < e → ∃ t₁, 0 ≤ t₁ ∧ ∀ t, t₁ ≤ t → ∀ l i, i ≠ j → |v t l i| ≤ e * (1 + t) := by
    intro e he
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (show (3 / 4 : ℝ) < 1 by norm_num)
    obtain ⟨t₁, ht₁, h1⟩ := hstep n
    refine ⟨t₁, ht₁, fun t ht l i hi => (h1 t ht l i hi).trans ?_⟩
    have h2 : (3 / 4 : ℝ) ^ n * δ ≤ e := by
      have : 0 < (3 / 4 : ℝ) ^ n := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right h2 (by linarith)
  intro l i
  rw [Metric.tendsto_atTop]
  by_cases hi : i = j
  · subst hi
    intro e he
    rw [Pi.single_eq_same]
    obtain ⟨η₀, hη₀, h1⟩ := hB (e / 2) (by positivity)
    obtain ⟨t₁, ht₁, h2⟩ := hsmall (min η₀ δ) (lt_min hη₀ hδ)
    refine ⟨max (t₁ + 1) (4 * (1 + t₁) / e), fun t ht => ?_⟩
    have ht1 : t₁ + 1 ≤ t := (le_max_left _ _).trans ht
    have ht2 : 4 * (1 + t₁) ≤ t * e := (div_le_iff₀ he).1 ((le_max_right _ _).trans ht)
    have ht0 : 0 < t := by linarith
    have h3 := (hac l i).sub_ge ht₁ (by linarith : t₁ ≤ t) (c := 1 - e / 2) (by
      filter_upwards [hrate] with τ h3 h4
      have h5 := (h3 (min η₀ δ) (by positivity) (min_le_right _ _) (hj τ (ht₁.trans h4.1.le)) (h2 τ h4.1.le) l).2.1
      exact (h1 _ (by positivity) (min_le_left _ _)).trans h5)
    have h4 := (hac l i).sub_le le_rfl ht0.le (c := 1) (by
      filter_upwards [hrate] with τ h3 h4
      exact (h3 δ hδ.le le_rfl (hj τ h4.1.le) (hd τ h4.1.le) l).2.2)
    have h6 := hj t₁ ht₁ l
    have h7 := (h0 l).2
    rw [Real.dist_eq, show t⁻¹ * v t l i - 1 = (v t l i - t) / t by field_simp, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0, abs_lt]
    constructor <;> nlinarith
  · intro e he
    rw [Pi.single_eq_of_ne hi]
    obtain ⟨t₁, ht₁, h2⟩ := hsmall (e / 3) (by positivity)
    refine ⟨t₁ + 1, fun t ht => ?_⟩
    have ht0 : 0 < t := by linarith
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.2 ht0), inv_mul_lt_iff₀ ht0]
    nlinarith [h2 t (by linarith) l i hi]

end

end SchattenPDeepLinearCriticalExponents
