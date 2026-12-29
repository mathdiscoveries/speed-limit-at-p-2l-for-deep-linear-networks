/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.ModeClock

/-!
# The order of the modes for p > L

Theorem C4(i) of the written proof, for `L ≥ 2`, `p > L` and aligned balanced starts `ε w` with all
`w_i > 0`: as `ε → 0+` the completion times converge to positive limits, and the sign of `κ` decides
their order.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ} {p : ℝ} {s : Fin r → ℝ}

theorem continuous_nfrac (hp : 1 < p) : Continuous fun x : Fin r → ℝ => nfrac L p s x := by
  have hq : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  unfold nfrac nrm
  refine Continuous.rpow_const ?_ fun _ => Or.inr (one_div_nonneg.2 (by linarith))
  exact continuous_finsetSum _ fun i _ => Continuous.rpow_const (by fun_prop) fun _ => Or.inr hq

/-- The change of variables behind the completion times: physical time as an integral over the clock. -/
theorem completion_times (hr : 0 < r) (hL : 0 < L) (hp : 1 < p) (hs : ∀ i, 0 < s i)
    (hi : IntervalIntegrable (clockRate L p) volume 0 1) {v : Fin r → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ Φ : ℝ → ℝ, Continuous Φ ∧ Φ 0 = 0 ∧ (∀ j, StrictMonoOn Φ (Icc 0 ((s j ^ orderExponent L p)⁻¹ * modeClock L p 1))) ∧
      ∀ η > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c : ℝ → Fin r → ℝ, IsFrac L p s c → (∀ i, c 0 i = ε * v i) →
        ∀ i, ∃ T, 0 ≤ T ∧ |T - Φ ((s i ^ orderExponent L p)⁻¹ * modeClock L p 1)| ≤ η ∧ c T i = 1 ∧
          ∀ t ∈ Ico 0 T, c t i < 1 := by
  obtain ⟨hK0, hKc, hK, hKm⟩ := modeClock_props hL hi
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := exists_inverse hKc hKm hK0
  set K := modeClock L p with hKdef
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hK1 : 0 < K 1 := by rw [← hK0]; exact hKm h01 h11 one_pos
  have hsk : ∀ i, 0 < s i ^ orderExponent L p := fun i => Real.rpow_pos_of_pos (hs i) _
  set κ : Fin r → ℝ := fun i => s i ^ orderExponent L p with hκ
  set H : (Fin r → ℝ) → ℝ := fun x => nfrac L p s fun i => g (x i) with hH
  have hHc : Continuous H := (continuous_nfrac hp).comp (continuous_pi fun i => hg.comp (continuous_apply i))
  set N : ℝ → ℝ := fun y => H fun i => κ i * y with hN
  have hNc : Continuous N := hHc.comp (continuous_pi fun i => by fun_prop)
  set Φ : ℝ → ℝ := fun y => ∫ z in (0 : ℝ)..y, N z with hΦ
  have hΦd : ∀ y, HasDerivAt Φ (N y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hNc.intervalIntegrable _ _) (hNc.stronglyMeasurableAtFilter _ _)
      hNc.continuousAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun y => (hΦd y).continuousAt
  have hΦC : ContDiff ℝ 1 Φ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun y => (hΦd y).differentiableAt, by rw [funext fun y => (hΦd y).deriv]; exact hNc⟩
  refine ⟨Φ, hΦc, by simp [hΦ], fun j => ?_, fun η hη => ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hΦc.continuousOn fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hΦd y).deriv]
    refine nfrac_pos (i := j) hL hs (hg3 _ ⟨mul_pos (hsk j) hy.1, ?_⟩)
    have := mul_lt_mul_of_pos_left hy.2 (hsk j)
    rwa [mul_inv_cancel_left₀ (hsk j).ne'] at this
  -- uniform control
  set Smax : ℝ := ∑ i, (κ i)⁻¹ * K 1 with hSmax
  have hSi : ∀ i, (κ i)⁻¹ * K 1 ≤ Smax := fun i => Finset.single_le_sum (f := fun i => (κ i)⁻¹ * K 1)
    (fun j _ => mul_nonneg (inv_nonneg.2 (hsk j).le) hK1.le) (Finset.mem_univ i)
  have hS0 : 0 ≤ Smax := Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.2 (hsk j).le) hK1.le
  set η₁ : ℝ := η / (2 * (Smax + 1)) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have hη₁S : η₁ * Smax ≤ η / 2 := by
    rw [hη₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  set B : Set (Fin r → ℝ) := Icc 0 fun i => κ i * Smax + 1 with hB
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := B) hHc.continuousOn) η₁ hη₁0
  have hsmallK : ∀ (i : Fin r) {x : ℝ}, 0 < x → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * v i < 1 ∧ K (ε * v i) < x := by
    intro i x hx
    have h1 : Tendsto (fun ε : ℝ => ε * v i) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun ε : ℝ => ε * v i := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * v i < 1 := h1.eventually (gt_mem_nhds one_pos)
    have h3 : Tendsto (fun ε : ℝ => ε * v i) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
      filter_upwards [h2, self_mem_nhdsWithin] with ε e1 e2
      exact ⟨(mul_pos e2 (hv i)).le, e1.le⟩
    have h4 := (hKc 0 h01).tendsto.comp h3
    rw [hK0] at h4
    exact h2.and (h4.eventually (gt_mem_nhds hx))
  have hΦi : ∀ i, ∃ x > 0, ∀ k ∈ Ico 0 x, |Φ ((κ i)⁻¹ * (K 1 - k)) - Φ ((κ i)⁻¹ * K 1)| < η / 2 := by
    intro i
    have h1 : Continuous fun k : ℝ => Φ ((κ i)⁻¹ * (K 1 - k)) := hΦc.comp (by fun_prop)
    obtain ⟨x, hx, h2⟩ := Metric.continuousAt_iff.1 h1.continuousAt (η / 2) (half_pos hη)
    refine ⟨x, hx, fun k hk => ?_⟩
    have h3 := @h2 k (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hk.1]; exact hk.2)
    rwa [Real.dist_eq, sub_zero] at h3
  choose x hx hx' using hΦi
  filter_upwards [eventually_all.2 fun i => hsmallK i (hx i), eventually_all.2 fun i => hsmallK i (lt_min hδ one_pos),
    self_mem_nhdsWithin] with ε e1 e2 hε c hc h0
  have hε0 : (0 : ℝ) < ε := hε
  have hk0 : ∀ i, 0 ≤ K (c 0 i) := fun i => by
    have := hKm.monotoneOn h01 ⟨(hc.pos 0 le_rfl i).le, hc.le 0 le_rfl i⟩ (hc.pos 0 le_rfl i).le
    rwa [hK0] at this
  obtain ⟨T, S, j, hT, hS0', hSm, hSc, hrel, hSac, hSd⟩ := hc.exists_clock hr hL hp hs hi fun i => by
    rw [h0]; exact (e1 i).1
  have hSmono : ∀ a b, 0 ≤ a → a ≤ b → S a ≤ S b := fun a b ha hab => hSm.monotoneOn ha (ha.trans hab) hab
  have hSnn : ∀ t, 0 ≤ t → 0 ≤ S t := fun t ht => hS0' ▸ hSmono 0 t le_rfl ht
  have hST : ∀ i, S (T i) = (κ i)⁻¹ * (K 1 - K (c 0 i)) := fun i => by
    have := hrel i (T i) ⟨(hT i).1.le, le_rfl⟩
    rw [(hT i).2.2.1] at this
    change K 1 - K (c 0 i) = κ i * S (T i) at this
    rw [this, inv_mul_cancel_left₀ (hsk i).ne']
  have hSle : ∀ t ∈ Icc 0 (T j), S t ≤ Smax := fun t ht => by
    refine (hSmono t _ ht.1 ht.2).trans ((hST j).le.trans (le_trans ?_ (hSi j)))
    exact mul_le_mul_of_nonneg_left (by linarith [hk0 j]) (inv_nonneg.2 (hsk j).le)
  -- the fractions through the clock
  have hfrac : ∀ t ∈ Icc 0 (T j), c t = fun i => g (κ i * S t + K (c 0 i)) := by
    intro t ht
    funext i
    rcases le_total t (T i) with h1 | h1
    · have h2 := hrel i t ⟨ht.1, h1⟩
      change K (c t i) - K (c 0 i) = κ i * S t at h2
      rw [← h2, sub_add_cancel, hg1 _ ⟨(hc.pos t ht.1 i).le, hc.le t ht.1 i⟩]
    · have h2 := hSmono _ _ (hT i).1.le h1
      rw [hST i] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (hsk i).le
      rw [mul_inv_cancel_left₀ (hsk i).ne'] at h3
      rw [hg2 _ (by change _ ≤ s i ^ orderExponent L p * S t + _; linarith)]
      exact le_antisymm (hc.le t ht.1 i) ((hT i).2.2.1 ▸ hc.mono _ _ (hT i).1.le h1 i)
  have hclose : ∀ t ∈ Icc 0 (T j), |N (S t) - nfrac L p s (c t)| ≤ η₁ := by
    intro t ht
    rw [hfrac t ht]
    have h1 : (fun i => κ i * S t) ∈ B := ⟨fun i => mul_nonneg (hsk i).le (hSnn t ht.1), fun i => by
      have := mul_le_mul_of_nonneg_left (hSle t ht) (hsk i).le
      change κ i * S t ≤ κ i * Smax + 1
      change κ i * S t ≤ κ i * Smax at this
      linarith⟩
    have hk1 : ∀ i, K (c 0 i) < min δ 1 := fun i => by rw [h0]; exact (e2 i).2
    have h2 : (fun i => κ i * S t + K (c 0 i)) ∈ B := ⟨fun i => add_nonneg (h1.1 i) (hk0 i), fun i => by
      have := mul_le_mul_of_nonneg_left (hSle t ht) (hsk i).le
      have h3 := (hk1 i).trans_le (min_le_right _ _)
      change κ i * S t + K (c 0 i) ≤ κ i * Smax + 1
      change κ i * S t ≤ κ i * Smax at this
      linarith⟩
    have h3 := hδ' _ h1 _ h2 (by
      rw [dist_pi_lt_iff hδ]
      intro i
      rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_nonneg (hk0 i)]
      exact (hk1 i).trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h3
    exact h3.le
  have hmain : ∀ b ∈ Icc 0 (T j), |Φ (S b) - b| ≤ η₁ * S b := by
    have h1 : ∀ b ∈ Ico 0 (T j), |Φ (S b) - b| ≤ η₁ * S b := by
      intro b hb
      have hΦS : AbsolutelyContinuousOnInterval (fun t => Φ (S t)) 0 b :=
        ac_comp (g := Φ) (c := 0) (d := Smax) hb.1 (hSac b hb) hΦC.contDiffOn fun t ht =>
          ⟨hSnn t ht.1, hSle t ⟨ht.1, ht.2.trans hb.2.le⟩⟩
      have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 b :=
        (LipschitzWith.id.lipschitzOnWith (s := uIcc 0 b)).absolutelyContinuousOnInterval
      have hder : ∀ᵐ t : ℝ, t ∈ Ioo 0 b → HasDerivAt S (nfrac L p s (c t))⁻¹ t ∧
          HasDerivAt (fun t => Φ (S t)) (N (S t) * (nfrac L p s (c t))⁻¹) t ∧ 0 < nfrac L p s (c t) := by
        filter_upwards [hSd] with t ht htb
        have h1 := ht ⟨htb.1, htb.2.trans hb.2⟩
        exact ⟨h1, (hΦd (S t)).comp t h1, nfrac_pos (i := j) hL hs
          ⟨hc.pos t htb.1.le j, (hT j).2.2.2 t ⟨htb.1.le, htb.2.trans hb.2⟩⟩⟩
      have h2 := ac_mono hb.1 ((hΦS.fun_add ((hSac b hb).const_mul η₁)).fun_sub hid) (by
        filter_upwards [hder] with t ht htb
        obtain ⟨d1, d2, d3⟩ := ht htb
        refine ⟨_, (d2.add (d1.const_mul η₁)).sub (hasDerivAt_id t), ?_⟩
        have h3 := abs_le.1 (hclose t ⟨htb.1.le, (htb.2.trans hb.2).le⟩)
        have : N (S t) * (nfrac L p s (c t))⁻¹ + η₁ * (nfrac L p s (c t))⁻¹ - 1 =
            (N (S t) - nfrac L p s (c t) + η₁) * (nfrac L p s (c t))⁻¹ := by
          rw [add_mul, sub_mul, mul_inv_cancel₀ d3.ne']; ring
        rw [this]
        exact mul_nonneg (by linarith) (inv_nonneg.2 d3.le))
      have h3 := ac_anti hb.1 ((hΦS.fun_sub ((hSac b hb).const_mul η₁)).fun_sub hid) (by
        filter_upwards [hder] with t ht htb
        obtain ⟨d1, d2, d3⟩ := ht htb
        refine ⟨_, (d2.sub (d1.const_mul η₁)).sub (hasDerivAt_id t), ?_⟩
        have h3 := abs_le.1 (hclose t ⟨htb.1.le, (htb.2.trans hb.2).le⟩)
        have : N (S t) * (nfrac L p s (c t))⁻¹ - η₁ * (nfrac L p s (c t))⁻¹ - 1 =
            (N (S t) - nfrac L p s (c t) - η₁) * (nfrac L p s (c t))⁻¹ := by
          rw [sub_mul, sub_mul, mul_inv_cancel₀ d3.ne']; ring
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.2 d3.le))
      have hΦ0 : Φ 0 = 0 := by simp [hΦ]
      simp only [hS0', hΦ0, mul_zero] at h2 h3
      rw [abs_le]
      constructor <;> linarith
    intro b hb
    have hTj := (hT j).1
    have hcl : closure (Ico 0 (T j)) = Icc 0 (T j) := closure_Ico hTj.ne
    refine le_on_closure (s := Ico 0 (T j)) (f := fun b => |Φ (S b) - b|) (g := fun b => η₁ * S b) h1 ?_ ?_
      (by rw [hcl]; exact hb)
    · rw [hcl]; exact ((hΦc.comp_continuousOn hSc).sub continuousOn_id).abs
    · rw [hcl]; exact continuousOn_const.mul hSc
  intro i
  refine ⟨T i, (hT i).1.le, ?_, (hT i).2.2.1, (hT i).2.2.2⟩
  have hTi : T i ∈ Icc 0 (T j) := ⟨(hT i).1.le, (hT i).2.1⟩
  have h1 := hmain (T i) hTi
  have h2 := (mul_le_mul_of_nonneg_left (hSle _ hTi) hη₁0.le).trans hη₁S
  have h3 := (hx' i (K (c 0 i)) ⟨hk0 i, by rw [h0]; exact (e1 i).2⟩).le
  rw [← hST i] at h3
  have h4 := abs_sub_le (T i) (Φ (S (T i))) (Φ ((κ i)⁻¹ * K 1))
  rw [abs_sub_comm (T i) (Φ (S (T i)))] at h4
  exact h4.trans (by linarith)

/-- **Theorem C4(i), the clock and the order of the modes for `p > L`.** Let `L ≥ 2`. The statement is
about aligned balanced solutions from `ε w`, `w_i > 0`, as `ε → 0+`. The number `K_p(1)` is finite. There
is a strictly increasing clock `S` with `S(0) = 0`, which depends on the solution, such that `K_p(c_i(t))
- s_i ^ κ S(t)` tends to `0`, uniformly in `t` until mode `i` completes. The time at which mode `i`
completes tends to a finite limit `τ_i > 0`. Modes with equal singular values have the same `τ_i`. For
distinct singular values, the larger one has the smaller `τ_i` if `L < p < 2 L`, and the larger `τ_i` if
`p > 2 L`. All `τ_i` are equal if `p = 2 L`. -/
theorem modes_complete_in_order {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : L < p) (w : Fin r → ℝ) (hw : ∀ i, 0 < w i) :
    IntervalIntegrable (clockRate L p) volume 0 1 ∧
    (∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ u : ℝ → Fin r → ℝ,
      IsAlignedSolution p M Q ε w u → ∃ S : ℝ → ℝ, S 0 = 0 ∧ StrictMonoOn S (Ici 0) ∧
        ∀ (i : Fin r) (t : ℝ), 0 ≤ t → (∀ t' ∈ Ico 0 t, modeFraction L s (u t') i < 1) →
          |modeClock L p (modeFraction L s (u t) i) - s i ^ orderExponent L p * S t| ≤ η) ∧
    ∃ τ : Fin r → ℝ, (∀ i, 0 < τ i) ∧
      (∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ u : ℝ → Fin r → ℝ,
        IsAlignedSolution p M Q ε w u → ∀ i, ∃ T : ℝ, 0 ≤ T ∧ |T - τ i| ≤ η ∧
          modeFraction L s (u T) i = 1 ∧ ∀ t ∈ Ico 0 T, modeFraction L s (u t) i < 1) ∧
      (∀ i j, s i = s j → τ i = τ j) ∧
      (p < 2 * L → ∀ i j, s j < s i → τ i < τ j) ∧
      (p = 2 * L → ∀ i j, τ i = τ j) ∧
      (2 * L < p → ∀ i j, s j < s i → τ j < τ i) := by
  have hL0 : 0 < L := by omega
  have hs := hM.2.2.2.1
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hpL : (L : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) < p := by linarith
  have hp1' : 1 < p := by exact_mod_cast hp1
  have hi := integrable_clockRate hL hpL
  obtain ⟨hK0, hKc, hK, hKm⟩ := modeClock_props hL0 hi
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hK1 : 0 < modeClock L p 1 := by rw [← hK0]; exact hKm h01 h11 one_pos
  have hv : ∀ i, 0 < w i / s i ^ (1 / (L : ℝ)) := fun i => div_pos (hw i) (Real.rpow_pos_of_pos (hs i) _)
  have hstart : ∀ {ε : ℝ} {u : ℝ → Fin r → ℝ}, IsAlignedSolution p M Q ε w u → ∀ i,
      modeFraction L s (u 0) i = ε * (w i / s i ^ (1 / (L : ℝ))) := fun hu i => by rw [hu.2]; exact frac_start i
  have hsmall := eventually_small hL0 hs w
  refine ⟨hi, fun η hη => ?_, ?_⟩
  · have h1 : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (w i / s i ^ (1 / (L : ℝ))) < 1 ∧
        modeClock L p (ε * (w i / s i ^ (1 / (L : ℝ)))) < η := by
      intro i
      have h1 : Tendsto (fun ε : ℝ => ε * (w i / s i ^ (1 / (L : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Continuous fun ε : ℝ => ε * (w i / s i ^ (1 / (L : ℝ))) := by fun_prop
        have h2 := h1.tendsto 0
        rw [zero_mul] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (w i / s i ^ (1 / (L : ℝ))) < 1 := h1.eventually (gt_mem_nhds one_pos)
      have h3 : Tendsto (fun ε : ℝ => ε * (w i / s i ^ (1 / (L : ℝ)))) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
        filter_upwards [h2, self_mem_nhdsWithin] with ε e1 e2
        exact ⟨(mul_pos e2 (hv i)).le, e1.le⟩
      have h4 := (hKc 0 h01).tendsto.comp h3
      rw [hK0] at h4
      exact h2.and (h4.eventually (gt_mem_nhds hη))
    obtain ⟨ε₀, hε₀, h2⟩ := exists_eps (hsmall.and (eventually_all.2 h1))
    refine ⟨ε₀, hε₀, fun ε hε u hu => ?_⟩
    obtain ⟨e1, e2⟩ := h2 ε hε
    have hc := hu.isFrac hL hM hQ hp1' hw hε.1 e1
    obtain ⟨T, S, j, hT, hS0, hSm, -, hrel, -, -⟩ := hc.exists_clock hr hL0 hp1 hs hi fun i => by
      rw [hstart hu]; exact (e2 i).1
    refine ⟨S, hS0, hSm, fun i t ht hti => ?_⟩
    have h3 : t ≤ T i := by
      by_contra hcon
      push Not at hcon
      exact (hti (T i) ⟨(hT i).1.le, hcon⟩).ne (hT i).2.2.1
    have h4 := hrel i t ⟨ht, h3⟩
    rw [← h4, sub_sub_cancel, hstart hu, abs_of_nonneg]
    · exact (e2 i).2.le
    · have h5 := mul_pos hε.1 (hv i)
      have h6 := hKm.monotoneOn h01 ⟨h5.le, (e2 i).1.le⟩ h5.le
      rwa [hK0] at h6
  · obtain ⟨Φ, hΦc, hΦ0, hΦm, hΦ⟩ := completion_times hr hL0 hp1 hs hi hv
    have hsk : ∀ i, 0 < s i ^ orderExponent L p := fun i => Real.rpow_pos_of_pos (hs i) _
    have hy : ∀ i, 0 < (s i ^ orderExponent L p)⁻¹ * modeClock L p 1 := fun i => mul_pos (inv_pos.2 (hsk i)) hK1
    have hlt : ∀ i j, s j ^ orderExponent L p < s i ^ orderExponent L p →
        Φ ((s i ^ orderExponent L p)⁻¹ * modeClock L p 1) < Φ ((s j ^ orderExponent L p)⁻¹ * modeClock L p 1) := by
      intro i j hij
      have h1 : (s i ^ orderExponent L p)⁻¹ * modeClock L p 1 < (s j ^ orderExponent L p)⁻¹ * modeClock L p 1 :=
        mul_lt_mul_of_pos_right (inv_strictAnti₀ (hsk j) hij) hK1
      exact hΦm j ⟨(hy i).le, h1.le⟩ ⟨(hy j).le, le_rfl⟩ h1
    have hden : (0 : ℝ) < L * (p - 1) := by positivity
    refine ⟨fun i => Φ ((s i ^ orderExponent L p)⁻¹ * modeClock L p 1), fun i => ?_, fun η hη => ?_, fun i j hij => ?_,
      fun h i j hij => ?_, fun h i j => ?_, fun h i j hij => ?_⟩
    · have := hΦm i ⟨le_rfl, (hy i).le⟩ ⟨(hy i).le, le_rfl⟩ (hy i)
      rwa [hΦ0] at this
    · obtain ⟨ε₀, hε₀, h2⟩ := exists_eps (hsmall.and (hΦ η hη))
      refine ⟨ε₀, hε₀, fun ε hε u hu i => ?_⟩
      obtain ⟨e1, e2⟩ := h2 ε hε
      exact e2 _ (hu.isFrac hL hM hQ hp1' hw hε.1 e1) (hstart hu) i
    · simp only [hij]
    · have h' : (p : ℝ) < 2 * L := by exact_mod_cast h
      exact hlt i j (Real.rpow_lt_rpow (hs j).le hij (div_pos (by linarith) hden))
    · have h' : (p : ℝ) = 2 * L := by exact_mod_cast h
      simp only [orderExponent, h', sub_self, zero_div, Real.rpow_zero]
    · have h' : (2 * L : ℝ) < p := by exact_mod_cast h
      exact hlt j i (Real.rpow_lt_rpow_of_neg (hs j) hij (div_neg_of_neg_of_pos (by linarith) hden))

end

end SchattenPDeepLinearCriticalExponents
