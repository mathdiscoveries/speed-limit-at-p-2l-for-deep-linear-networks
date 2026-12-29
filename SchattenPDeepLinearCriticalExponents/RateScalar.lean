/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.OneAtATime

/-!
# The rate for aligned balanced starts: scalar part

The scalar estimates behind Theorem B4 of the written proof, for `L ≥ 2`, `p = 2 L` and positive
singular values. There `κ = 0`, so the clocks of any two incomplete modes differ by a constant, and
until the largest fraction reaches `1/2` the largest and the smallest fraction enclose the straight
line up to the stated error.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L r : ℕ} {p : ℝ} {s : Fin r → ℝ} {c : ℝ → Fin r → ℝ}

/-- Orders the speeds of the modes until the largest fraction is `1/2`. -/
theorem base_mono (hL : 2 ≤ L) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x ^ (L - 1) * (1 - x ^ L) ≤ y ^ (L - 1) * (1 - y ^ L) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl]
  have hy0 : 0 ≤ y := hx.trans hxy
  have h1 : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx hxy n
  have h2 : 0 ≤ x ^ n := pow_nonneg hx n
  have h3 : y ^ n ≤ 1 := pow_le_one₀ hy0 (by linarith)
  -- `x ↦ x (1 - x ^ (n+2)) x ^ n`, first with the powers `x ^ n` frozen
  have h4 : 0 ≤ (y - x) * (1 - y ^ n * (x ^ 2 + x * y + y ^ 2)) := by
    refine mul_nonneg (by linarith) ?_
    have h5 : x ^ 2 + x * y + y ^ 2 ≤ 3 / 4 := by nlinarith
    have h6 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by positivity
    nlinarith [mul_le_mul h3 h5 h6 zero_le_one]
  have h7 : x * (1 - x ^ n * x ^ 2) - x * (1 - y ^ n * x ^ 2) = x ^ 3 * (y ^ n - x ^ n) := by ring
  have h9 : x ^ n * (x ^ 3 * (y ^ n - x ^ n)) ≤ (y ^ n - x ^ n) * (y * (1 - y ^ n * y ^ 2)) := by
    have e1 : x ^ n * x ^ 3 ≤ y * (1 - y ^ n * y ^ 2) := by
      have e2 : x ^ n ≤ 1 := h1.trans h3
      have e3 : x ^ 3 ≤ y * y ^ 2 := by
        calc x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx hxy 3
          _ = _ := by ring
      have e4 : y ^ 2 ≤ 1 / 4 := by nlinarith
      have e5 : 0 ≤ y ^ n := pow_nonneg hy0 n
      have e6 : y ^ n * y ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg y]
      calc x ^ n * x ^ 3 ≤ 1 * x ^ 3 := mul_le_mul_of_nonneg_right e2 (by positivity)
        _ ≤ y * (1 / 4) := by rw [one_mul]; exact e3.trans (mul_le_mul_of_nonneg_left e4 hy0)
        _ ≤ y * (1 - y ^ n * y ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hy0
    calc _ = (y ^ n - x ^ n) * (x ^ n * x ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by linarith)
  have h10 := mul_nonneg h2 h4
  have e : ∀ z : ℝ, z ^ (n + 1) * (1 - z ^ (n + 2)) = z ^ n * (z * (1 - z ^ n * z ^ 2)) := fun z => by ring
  rw [e, e]
  nlinarith [h9, h10]

theorem amp_rpow (hL : 0 < L) (hp : p = 2 * L) {i : Fin r} (hs : 0 < s i) : amp L s i ^ (p / (p - 1)) = s i ^ 2 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : amp L s i = s i ^ (1 + (1 / (L : ℝ)) * (L - 1)) := by
    rw [amp, Real.rpow_add hs, Real.rpow_one, Real.rpow_mul hs.le, ← Real.rpow_natCast, Nat.cast_sub hL, Nat.cast_one]
  rw [h1, ← Real.rpow_mul hs.le, ← Real.rpow_natCast, hp]
  congr 1
  have hD : (2 * (L : ℝ) - 1) ≠ 0 := by linarith
  have hL0 : (L : ℝ) ≠ 0 := by linarith
  push_cast
  rw [mul_div_assoc', div_eq_iff hD]
  field_simp
  ring

/-- The number `(∑ s_i²) ^ (1/(2L))`, which is `‖M‖_F ^ (1/L)`. -/
def sig (L : ℕ) (s : Fin r → ℝ) : ℝ := (∑ i, s i ^ 2) ^ (1 / (2 * (L : ℝ)))

/-- The normalisation at `p = 2 L`, where the weights `s_i²` in it do not depend on the mode speeds. -/
theorem nfrac_two (hL : 0 < L) (hp : p = 2 * L) (hs : ∀ i, 0 < s i) {x : Fin r → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    {b : ℝ} (hb : 0 < b) :
    ((∀ i, x i ^ (L - 1) * (1 - x i ^ L) ≤ b) → nfrac L p s x ≤ sig L s * b ^ (1 / (p - 1))) ∧
    ((∀ i, b ≤ x i ^ (L - 1) * (1 - x i ^ L)) → sig L s * b ^ (1 / (p - 1)) ≤ nfrac L p s x) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq : 0 < p / (p - 1) := div_pos hp0 hp1
  have hS0 : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∀ i, |amp L s i * (x i ^ (L - 1) * (1 - x i ^ L))| ^ (p / (p - 1)) =
      s i ^ 2 * (x i ^ (L - 1) * (1 - x i ^ L)) ^ (p / (p - 1)) := fun i => by
    have h2 := base_pos hL (hx i)
    rw [abs_of_pos (mul_pos (amp_pos (hs i)) h2), Real.mul_rpow (amp_pos (hs i)).le h2.le, amp_rpow hL hp (hs i)]
  have h2 : sig L s * b ^ (1 / (p - 1)) = (∑ i, s i ^ 2 * b ^ (p / (p - 1))) ^ (1 / p) := by
    rw [← Finset.sum_mul, Real.mul_rpow hS0 (by positivity), ← Real.rpow_mul hb.le, sig, ← hp]
    congr 2
    field_simp
  have h3 : nfrac L p s x = (∑ i, s i ^ 2 * (x i ^ (L - 1) * (1 - x i ^ L)) ^ (p / (p - 1))) ^ (1 / p) := by
    rw [nfrac, nrm]; simp only [h1]
  rw [h2, h3]
  constructor
  · intro h
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (base_pos hL (hx i)).le _)) (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (base_pos hL (hx i)).le (h i) hq.le) (sq_nonneg _)
  · intro h
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg hb.le _)) (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le (h i) hq.le) (sq_nonneg _)

theorem sig_pos (hr : 0 < r) (hs : ∀ i, 0 < s i) : 0 < sig L s :=
  Real.rpow_pos_of_pos (Finset.sum_pos (fun i _ => pow_pos (hs i) 2) ⟨⟨0, hr⟩, Finset.mem_univ _⟩) _

/-- Turns bounds for clocks into bounds for fractions. -/
theorem sub_le_clock (hL : 0 < L) (hp : 1 < p) {P : ℝ → ℝ} (hP : IsClock L p P) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < 1) : y - x ≤ P y - P x := by
  have hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => P x - x) (clockRate L p z - 1) z := fun z hz =>
    (hP z hz).fun_sub (hasDerivAt_id z)
  have h1 : MonotoneOn (fun x => P x - x) (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt) fun z hz => ?_
    replace hz := interior_subset hz
    rw [(hd z hz).deriv, sub_nonneg, clockRate]
    refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (base_pos hL hz) ?_ (neg_nonpos.2 (one_div_nonneg.2 (by linarith)))
    exact (mul_le_of_le_one_left (sub_nonneg.2 (pow_le_one₀ hz.1.le hz.2.le)) (pow_le_one₀ hz.1.le hz.2.le)).trans
      (by linarith [pow_pos hz.1 L])
  have := h1 ⟨hx, hxy.trans_lt hy⟩ ⟨hx.trans_le hxy, hy⟩ hxy
  simp only at this
  linarith

/-- The scalar core of Theorem B4. The numbers `z_i` are `w_i / s_i ^ (1/L)`, and `t / sig L s` is the
straight line for the fractions. -/
theorem rate_scalar (hL : 2 ≤ L) (hp : p = 2 * L) (hs : ∀ i, 0 < s i) {z : Fin r → ℝ} (hz : ∀ i, 0 < z i)
    {i₁ i₂ : Fin r} (h1 : ∀ i, z i ≤ z i₁) (h2 : ∀ i, z i₂ ≤ z i) : ∃ C > (0 : ℝ), ∃ d : ℝ, (z i₂ < z i₁ → 0 < d) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c : ℝ → Fin r → ℝ, IsFrac L p s c → (∀ i, c 0 i = ε * z i) →
        ∃ t₀, 0 ≤ t₀ ∧ c t₀ i₁ = 1 / 2 ∧ (∀ t ∈ Icc 0 t₀, ∀ i, c t i ≤ 1 / 2 ∧
          |c t i - t / sig L s| ≤ C * ε ^ ((L : ℝ) / (2 * L - 1))) ∧
          d * ε ^ ((L : ℝ) / (2 * L - 1)) ≤ c t₀ i₁ - c t₀ i₂ := by
  have hL0 : 0 < L := by omega
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hp1 : 1 < p := by linarith
  have hr : 0 < r := i₁.pos
  have hσ := sig_pos (L := L) hr hs
  set σ := sig L s with hσdef
  have hP := isClock_half (p := p) hL0
  set P := fun x => ∫ y in (1 / 2 : ℝ)..x, clockRate L p y with hPdef
  have hPm := hP.strictMonoOn hL0
  set β : ℝ := (L : ℝ) / (2 * L - 1) with hβ
  have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
  have hβ1 : β < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hE : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ β / β) (x ^ (-(((L : ℝ) - 1) / (p - 1)))) x := by
    intro x hx
    have h3 := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hx.1.ne')).div_const β
    rw [mul_div_cancel_left₀ _ hβ0.ne'] at h3
    convert h3 using 2
    have hD : 2 * (L : ℝ) - 1 ≠ 0 := by linarith
    rw [hβ, hp, div_sub_one hD, ← neg_div]; congr 1; ring
  have hκ : orderExponent L p = 0 := by rw [orderExponent, hp, sub_self, zero_div]
  -- the clock at the start
  set A : ℝ := 2 * (z i₁ ^ β / β) with hA
  have hA0 : 0 < A := by have := Real.rpow_pos_of_pos (hz i₁) β; positivity
  have hstart : ∀ ε > 0, ε * z i₁ ≤ 1 / 2 → ∀ i, P (ε * z i₁) - P (ε * z i) ≤ A * ε ^ β := by
    intro ε hε hs1 i
    have h3 := clock_le hL0 hp1 hP hE (mul_pos hε (hz i)) (mul_le_mul_of_nonneg_left (h1 i) hε.le) (by linarith)
    have hx0 : 0 < ε * z i₁ := mul_pos hε (hz i₁)
    have h4 : (1 - (ε * z i₁) ^ L) ^ (-(1 / (p - 1))) ≤ 2 := by
      have h5 : (ε * z i₁) ^ L ≤ 1 / 2 := (pow_le_of_le_one hx0.le (by linarith) hL0.ne').trans hs1
      have h6 : 1 / (p - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      calc _ ≤ (1 / 2 : ℝ) ^ (-(1 / (p - 1))) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith)
              (neg_nonpos.2 (one_div_nonneg.2 (by linarith)))
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        _ = 2 := by rw [Real.rpow_neg_one]; norm_num
    have h7 : (ε * z i) ^ β / β ≤ (ε * z i₁) ^ β / β := by
      have := Real.rpow_le_rpow (mul_pos hε (hz i)).le (mul_le_mul_of_nonneg_left (h1 i) hε.le) hβ0.le
      gcongr
    have h8 : 0 ≤ (ε * z i) ^ β / β := by have := mul_pos hε (hz i); positivity
    calc _ ≤ 2 * ((ε * z i₁) ^ β / β - (ε * z i) ^ β / β) := h3.trans (mul_le_mul_of_nonneg_right h4 (by linarith))
      _ ≤ 2 * ((ε * z i₁) ^ β / β) := by linarith
      _ = A * ε ^ β := by rw [Real.mul_rpow hε.le (hz i₁).le, hA]; ring
  -- a bound of the clock rate on `[1/4, 1/2]`
  obtain ⟨B, hB0, hB⟩ : ∃ B > 0, ∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2), clockRate L p x ≤ B := by
    have h3 := isCompact_Icc.exists_bound_of_continuousOn ((continuousOn_clockRate (p := p) hL0).mono
      (fun x (hx : x ∈ Icc (1 / 4 : ℝ) (1 / 2)) => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    obtain ⟨B, hB⟩ := h3
    exact ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx =>
      (le_abs_self _).trans ((hB x hx).trans (le_max_left _ _))⟩
  have hβt : Tendsto (fun ε : ℝ => A * ε ^ β) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun ε : ℝ => A * ε ^ β := continuous_const.mul (Real.continuous_rpow_const hβ0.le)
    have h4 := h3.tendsto 0
    rw [Real.zero_rpow hβ0.ne', mul_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hzt : Tendsto (fun ε : ℝ => ε * z i₁) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun ε : ℝ => ε * z i₁ := by fun_prop
    have h4 := h3.tendsto 0
    rw [zero_mul] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine ⟨z i₁ + A, by linarith [hz i₁], (z i₁ ^ β / β - z i₂ ^ β / β) / B, fun h => ?_, ?_⟩
  · refine div_pos (sub_pos.2 (div_lt_div_of_pos_right (Real.rpow_lt_rpow (hz i₂).le h hβ0) hβ0)) hB0
  filter_upwards [self_mem_nhdsWithin, hzt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hβt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)), Ioo_mem_nhdsGT zero_lt_one] with ε hε e1 e2 e3 c hc h0
  have hε0 : (0 : ℝ) < ε := hε
  obtain ⟨t₀, ht₀, hct⟩ := hc.exists_eq hL0 hp1 hs (i := i₁) (θ := 1 / 2) (by rw [h0]; exact e1.le) (by norm_num)
  -- the clocks differ by constants
  have hrel : ∀ t, 0 ≤ t → ∀ i j, c t i < 1 → c t j < 1 → P (c t i) - P (c t j) = P (ε * z i) - P (ε * z j) := by
    intro t ht i j hi hj
    have h3 := hc.clock_rel hL0 hs hP ht hi hj
    rw [hκ, Real.rpow_zero, Real.rpow_zero, inv_one, one_mul, one_mul, h0, h0] at h3
    linarith
  have hzP : ∀ i, P (ε * z i) ≤ P (ε * z i₁) := fun i => by
    have h3 := mul_le_mul_of_nonneg_left (h1 i) hε0.le
    exact hPm.monotoneOn ⟨mul_pos hε0 (hz i), h3.trans_lt (by linarith)⟩ ⟨mul_pos hε0 (hz i₁), by linarith⟩ h3
  have hzP2 : ∀ i, P (ε * z i₂) ≤ P (ε * z i) := fun i => by
    have h3 := mul_le_mul_of_nonneg_left (h2 i) hε0.le
    have h4 := mul_le_mul_of_nonneg_left (h1 i) hε0.le
    exact hPm.monotoneOn ⟨mul_pos hε0 (hz i₂), h3.trans_lt (h4.trans_lt (by linarith))⟩
      ⟨mul_pos hε0 (hz i), h4.trans_lt (by linarith)⟩ h3
  have hle1 : ∀ t ∈ Icc 0 t₀, c t i₁ ≤ 1 / 2 := fun t ht => hct ▸ hc.mono t t₀ ht.1 ht.2 i₁
  have hord : ∀ t ∈ Icc 0 t₀, ∀ i, c t i < 1 → c t i ≤ c t i₁ := by
    intro t ht i hi
    have h3 := hle1 t ht
    have h4 := hrel t ht.1 i i₁ hi (by linarith)
    exact (hPm.le_iff_le ⟨hc.pos t ht.1 i, hi⟩ ⟨hc.pos t ht.1 i₁, by linarith⟩).1 (by linarith [hzP i])
  have hlt : ∀ t ∈ Icc 0 t₀, ∀ i, c t i < 1 := by
    intro t ht i
    by_contra hcon
    push Not at hcon
    obtain ⟨t', ht', h3⟩ := intermediate_value_Icc ht.1 (hc.continuousOn i ht.1)
      (show (3 / 4 : ℝ) ∈ Icc (c 0 i) (c t i) from ⟨by
        rw [h0]; linarith [mul_le_mul_of_nonneg_left (h1 i) hε0.le], by linarith⟩)
    replace h3 : c t' i = 3 / 4 := h3
    have h4 : t' ∈ Icc 0 t₀ := ⟨ht'.1, ht'.2.trans ht.2⟩
    have h5 := hord t' h4 i (by rw [h3]; norm_num)
    linarith [hle1 t' h4]
  have hhalf : ∀ t ∈ Icc 0 t₀, ∀ i, c t i ≤ 1 / 2 := fun t ht i => (hord t ht i (hlt t ht i)).trans (hle1 t ht)
  have hord2 : ∀ t ∈ Icc 0 t₀, ∀ i, c t i₂ ≤ c t i := by
    intro t ht i
    have h4 := hrel t ht.1 i₂ i (hlt t ht i₂) (hlt t ht i)
    exact (hPm.le_iff_le ⟨hc.pos t ht.1 i₂, hlt t ht i₂⟩ ⟨hc.pos t ht.1 i, hlt t ht i⟩).1 (by linarith [hzP2 i])
  have hdiff : ∀ t ∈ Icc 0 t₀, c t i₁ - c t i₂ ≤ A * ε ^ β := by
    intro t ht
    have h3 := sub_le_clock hL0 hp1 hP (hc.pos t ht.1 i₂) (hord2 t ht i₁) (hlt t ht i₁)
    rw [hrel t ht.1 i₁ i₂ (hlt t ht i₁) (hlt t ht i₂)] at h3
    exact h3.trans (hstart ε hε0 e1.le i₂)
  -- the speeds of the largest and of the smallest fraction
  have hspeed : ∀ t ∈ Icc 0 t₀, c 0 i₁ + t / σ ≤ c t i₁ ∧ c t i₂ ≤ c 0 i₂ + t / σ := by
    intro t ht
    have hlin : AbsolutelyContinuousOnInterval (fun t : ℝ => σ⁻¹ * t) 0 t :=
      (LipschitzWith.id.lipschitzOnWith (s := uIcc 0 t)).absolutelyContinuousOnInterval.const_mul σ⁻¹
    have hN : ∀ τ ∈ Ioo 0 t, ∀ i, 0 < nfrac L p s (c τ) ∧ 0 < c τ i ^ (L - 1) * (1 - c τ i ^ L) := fun τ hτ i => by
      have hm : τ ∈ Icc 0 t₀ := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
      have h3 : c τ i ∈ Ioo (0 : ℝ) 1 := ⟨hc.pos τ hτ.1.le i, hlt τ hm i⟩
      exact ⟨nfrac_pos hL0 hs h3, base_pos hL0 h3⟩
    have h3 := ac_mono ht.1 (((hc.ac i₁).on le_rfl ht.1).fun_sub hlin) (by
      filter_upwards [ae_Ioo_of_ae hc.ode le_rfl (b := t)] with τ d hτ
      have hm : τ ∈ Icc 0 t₀ := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
      refine ⟨_, (d hτ i₁ (hlt τ hm i₁)).sub ((hasDerivAt_id τ).const_mul _), ?_⟩
      obtain ⟨n1, n2⟩ := hN τ hτ i₁
      have h4 := (nfrac_two hL0 hp hs (fun i => ⟨hc.pos τ hτ.1.le i, hlt τ hm i⟩) n2).1 fun i =>
        base_mono hL (hc.pos τ hτ.1.le i).le (hord τ hm i (hlt τ hm i)) (hle1 τ hm)
      rw [hκ, Real.rpow_zero, mul_one, mul_one, sub_nonneg, inv_mul_eq_div, le_div_iff₀ n1, inv_mul_le_iff₀ hσ]
      exact h4)
    have h5 := ac_anti ht.1 (((hc.ac i₂).on le_rfl ht.1).fun_sub hlin) (by
      filter_upwards [ae_Ioo_of_ae hc.ode le_rfl (b := t)] with τ d hτ
      have hm : τ ∈ Icc 0 t₀ := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
      refine ⟨_, (d hτ i₂ (hlt τ hm i₂)).sub ((hasDerivAt_id τ).const_mul _), ?_⟩
      obtain ⟨n1, n2⟩ := hN τ hτ i₂
      have h4 := (nfrac_two hL0 hp hs (fun i => ⟨hc.pos τ hτ.1.le i, hlt τ hm i⟩) n2).2 fun i =>
        base_mono hL (hc.pos τ hτ.1.le i₂).le (hord2 τ hm i) (hhalf τ hm i)
      rw [hκ, Real.rpow_zero, mul_one, mul_one, sub_nonpos, inv_mul_eq_div, div_le_iff₀ n1, inv_mul_eq_div,
        le_div_iff₀ hσ, mul_comm]
      exact h4)
    simp only [mul_zero, sub_zero] at h3 h5
    rw [div_eq_inv_mul]
    constructor <;> linarith
  have hεβ : ε ≤ ε ^ β := by
    conv_lhs => rw [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 e3.2.le hβ1.le
  have hzε : ε * z i₁ ≤ z i₁ * ε ^ β := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hεβ (hz i₁).le
  have hεβ0 : 0 < ε ^ β := Real.rpow_pos_of_pos hε0 _
  refine ⟨t₀, ht₀, hct, fun t ht i => ⟨hhalf t ht i, ?_⟩, ?_⟩
  · obtain ⟨h3, h4⟩ := hspeed t ht
    rw [h0] at h3 h4
    have h5 := hdiff t ht
    have h6 := hord t ht i (hlt t ht i)
    have h7 := hord2 t ht i
    have h8 := mul_pos hε0 (hz i₁)
    have h9 := mul_le_mul_of_nonneg_left (h1 i₂) hε0.le
    have h10 : 0 < z i₁ * ε ^ β := mul_pos (hz i₁) hεβ0
    rw [abs_le, add_mul]
    constructor <;> linarith
  · have hm : t₀ ∈ Icc 0 t₀ := ⟨ht₀, le_rfl⟩
    have h3 := hdiff t₀ hm
    have h4 : 1 / 4 ≤ c t₀ i₂ := by linarith
    have h5 : P (c t₀ i₁) - P (c t₀ i₂) ≤ B * (c t₀ i₁ - c t₀ i₂) := by
      have hd : ∀ y ∈ Icc (1 / 4 : ℝ) (1 / 2), HasDerivAt (fun x => B * x - P x) (B * 1 - clockRate L p y) y := fun y hy =>
        ((hasDerivAt_id y).const_mul B).fun_sub (hP y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have h6 : MonotoneOn (fun x => B * x - P x) (Icc (1 / 4) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
          (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
        replace hy := interior_subset hy
        rw [(hd y hy).deriv, mul_one, sub_nonneg]
        exact hB y hy
      have := h6 ⟨h4, hhalf t₀ hm i₂⟩ ⟨h4.trans (hord2 t₀ hm i₁), hct.le⟩ (hord2 t₀ hm i₁)
      simp only at this
      linarith
    rw [hrel t₀ ht₀ i₁ i₂ (hlt t₀ hm i₁) (hlt t₀ hm i₂)] at h5
    have h6 := clock_ge hL0 hp1 hP hE (mul_pos hε0 (hz i₂)) (mul_le_mul_of_nonneg_left (h1 i₂) hε0.le) (by linarith)
    rw [Real.mul_rpow hε0.le (hz _).le, Real.mul_rpow hε0.le (hz _).le] at h6
    rw [div_mul_eq_mul_div, div_le_iff₀ hB0]
    calc _ = ε ^ β * z i₁ ^ β / β - ε ^ β * z i₂ ^ β / β := by ring
      _ ≤ _ := by linarith

end

end SchattenPDeepLinearCriticalExponents
