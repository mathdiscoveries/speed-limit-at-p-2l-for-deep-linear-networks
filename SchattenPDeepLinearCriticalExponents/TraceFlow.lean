/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Aligned
public import SchattenPDeepLinearCriticalExponents.AlignedUnique
public import SchattenPDeepLinearCriticalExponents.TraceSpeed

/-!
# Aligned balanced solutions for the trace norm

For `p = 1` the steepest direction need not be unique. This module constructs solutions of the flow for
`p = 1` as limits of solutions for exponents that decrease to `1`, with the energy form of the flow for
`p = 1`. `TraceHit.lean` applies this to aligned balanced solutions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

/-! ### Steepest directions for the trace norm -/

theorem frob_le_sval_zero {m n : ℕ} (G X : Matrix (Fin m) (Fin n) ℝ) : frob G X ≤ sval G 0 * schatten 1 X := by
  have h1 := frob_le_mul (p := ∞) (by simp) X G
  rwa [frob_comm, dnorm_eq_schatten_one, schatten_top, mul_comm] at h1

/-- The largest derivative of the potential for `p = 1`, which `rate` does not cover. -/
def rateOne (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : ℝ :=
  ∑ l, sval (grad (res M 1 W) W l) 0

theorem continuous_rateOne (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    Continuous fun W : Layers h => rateOne M W := by
  refine continuous_finsetSum _ fun l _ => ?_
  have h1 := (continuous_grad_res M l).comp (Continuous.prodMk_right (1 : ℝ))
  have h2 := (continuous_sval 0).comp h1
  exact h2

theorem dpot_le_rateOne (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) {X : Layers h}
    (hX : ∀ l, schatten 1 (lay X l) ≤ 1) : dpot M 1 W X ≤ rateOne M W :=
  Finset.sum_le_sum fun l _ => (frob_le_sval_zero _ _).trans
    (mul_le_of_le_one_right (sval_nonneg _ _) (hX l))

theorem steepest_one_of_rate (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) {X : Layers h}
    (hX : ∀ l, schatten 1 (lay X l) ≤ 1) (h1 : rateOne M W ≤ dpot M 1 W X) (l : Fin L) :
    IsSteepest 1 (M - net W) W l (X l) := by
  have h2 : ∀ l ∈ Finset.univ, frob (grad (res M 1 W) W l) (lay X l) ≤ sval (grad (res M 1 W) W l) 0 := fun l _ =>
    (frob_le_sval_zero _ _).trans (mul_le_of_le_one_right (sval_nonneg _ _) (hX l))
  have h3 := (Finset.sum_eq_sum_iff_of_le h2).1 (le_antisymm (Finset.sum_le_sum h2) h1) l (Finset.mem_univ l)
  have h4 : res M 1 W = M - net W := by rw [res, one_smul]
  rw [h4] at h3
  rw [isSteepest_iff]
  refine ⟨hX l, fun Y hY => ?_⟩
  change _ ≤ frob _ (lay X l)
  rw [h3]
  exact (frob_le_sval_zero _ _).trans (mul_le_of_le_one_right (sval_nonneg _ _) hY)

theorem Speed.hasUnitSpeed_one {W : ℝ → Layers h} (hW : Speed 1 W) : HasUnitSpeed 1 W := by
  filter_upwards [(hW.isPath one_ne_zero).ae_hasDerivAt, ae_pos] with t ht h0 l
  refine le_of_tendsto' (tendsto_schatten_one tendsto_const_nhds tendsto_id) fun k => ?_
  have hp := coe_gt (one_lt_nearOne k)
  change schatten (nearOne k) (lay (velocity W t) l) ≤ 1
  rw [schatten_le_iff hp _ zero_le_one]
  intro G
  have h1 := hasDerivAt_frob (A := fun _ => G) (A' := 0) (B := fun s => lay (W s) l)
    (B' := lay (velocity W t) l) (fun i j => hasDerivAt_const t (G i j)) (ht l)
  rw [frob_zero_left, zero_add] at h1
  rw [one_mul]
  refine deriv_le_of_right h1 fun s hs => ?_
  rw [← frob_sub_right]
  exact (frob_le_mul hp G _).trans (mul_le_mul_of_nonneg_left ((schatten_le_one (one_lt_nearOne k) _).trans
    (hW t s h0.le (le_of_lt hs) l)) (dnorm_nonneg _ G))

/-- The energy form of the flow for `p = 1`, as `Energy.gflow` for `p > 1`. -/
theorem flow_one_of_energy {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : ℝ → Layers h} (hW : Speed 1 W)
    (he : ∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, rateOne M (W s) ≤ pot M 1 (W t) - pot M 1 (W 0)) : Flow 1 M W := by
  have hpath := hW.isPath one_ne_zero
  have hu := hW.hasUnitSpeed_one
  have hint : ∀ n : ℕ, IntervalIntegrable (fun s => rateOne M (W s)) volume 0 n := fun n =>
    (((continuous_rateOne M).comp_continuousOn (hW.continuousOn one_ne_zero)).mono fun _ hx =>
      (le_min le_rfl (Nat.cast_nonneg n)).trans hx.1).intervalIntegrable
  refine ⟨hpath, ?_⟩
  have h1 : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), HasDerivAt (fun s => pot M 1 (W s))
      (dpot M 1 (W t) (velocity W t)) t ∧ dpot M 1 (W t) (velocity W t) ≤ rateOne M (W t) := by
    filter_upwards [hpath.ae_hasDerivAt, hu] with t ht h2
    exact ⟨hasDerivAt_pot M 1 ht, dpot_le_rateOne M (W t) h2⟩
  have h2 : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) n → rateOne M (W t) - deriv (fun s => pot M 1 (W s)) t = 0 := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hac := (isAC_pot M 1 hpath).on le_rfl hn
    have hi := (hint n).sub hac.intervalIntegrable_deriv
    have h0 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) n)), 0 ≤ rateOne M (W t) - deriv (fun s => pot M 1 (W s)) t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      rw [ae_restrict_iff' measurableSet_Ici] at h1
      filter_upwards [h1] with t ht hmem
      obtain ⟨h2, h3⟩ := ht hmem.1.le
      rw [h2.deriv]
      exact sub_nonneg.2 h3
    have h3 : ∫ t in (0 : ℝ)..n, (rateOne M (W t) - deriv (fun s => pot M 1 (W s)) t) = 0 := by
      refine le_antisymm ?_ (intervalIntegral.integral_nonneg_of_ae_restrict hn ?_)
      · rw [intervalIntegral.integral_sub (hint n) hac.intervalIntegrable_deriv, hac.integral_deriv_eq_sub]
        exact sub_nonpos.2 (he n hn)
      · rwa [Measure.restrict_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))] at h0
    rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hn h0 hi] at h3
    exact (ae_restrict_iff' measurableSet_Ioc).1 h3
  rw [ae_restrict_iff' measurableSet_Ici] at h1 ⊢
  have hu' := (ae_restrict_iff' measurableSet_Ici).1 hu
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h1, hu', ae_all_iff.2 h2, h0] with t ht h3 h4 h5 hmem
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have h6 := h4 n ⟨lt_of_le_of_ne hmem (Ne.symm h5), hn⟩
  rw [(ht hmem).1.deriv] at h6
  exact steepest_one_of_rate M (W t) (h3 hmem) (sub_eq_zero.1 h6).le

/-- The passage `p → 1` for solutions of the flow. -/
theorem exists_limit_flow_one (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {z : ℕ → ℝ → Layers h}
    (hz : ∀ n, Flow (nearOne n) M (z n)) {w : Layers h} (h0 : ∀ n, z n 0 = w) :
    ∃ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ ∧ Flow 1 M Y ∧ Y 0 = w ∧
      ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => z (φ n) t) atTop (𝓝 (Y t)) := by
  have hp := fun n => coe_gt (one_lt_nearOne n)
  have hG := fun n => flow_iff_gflow.1 (hz n)
  have hs0 : ∀ n, Speed ∞ (z n) := fun n s t h1 h2 l => by
    rw [schatten_top]
    exact (sval_le_schatten (zero_lt_one.trans (hp n)).ne' _ 0).trans ((hG n).speed (hp n) s t h1 h2 l)
  have hs : NearSpeed ∞ z fun _ => 0 := fun n s t h1 h2 l => by
    rw [add_zero]; exact hs0 n s t h1 h2 l
  obtain ⟨φ, Y, hφ, hY, hY0, hu⟩ := exists_limit ENNReal.top_ne_zero z _ tendsto_const_nhds (fun _ => le_rfl) hs w
    (by simp only [h0]; exact tendsto_const_nhds)
  have hlim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => z (φ n) t) atTop (𝓝 (Y t)) := fun t ht =>
    (hu t).tendsto_at ⟨ht, le_rfl⟩
  have hY1 : Speed 1 Y := fun s t h1 h2 l => by
    have c1 := ((continuous_lay l).tendsto (Y t)).comp (hlim t (h1.trans h2))
    have c2 := ((continuous_lay l).tendsto (Y s)).comp (hlim s h1)
    exact le_of_tendsto' (tendsto_schatten_one (c1.sub c2) hφ.tendsto_atTop) fun n =>
      (hG (φ n)).speed (hp (φ n)) s t h1 h2 l
  refine ⟨φ, Y, hφ, flow_one_of_energy hY1 fun t ht => ?_, hY0, hlim⟩
  have hbd : ∀ n, ∀ s ∈ Icc 0 t, ‖z n s‖ ≤ ‖w‖ + layBound h * t := fun n s hs => by
    have h1 := (hs0 n).norm_sub_le ENNReal.top_ne_zero le_rfl hs.1
    have h3 := norm_le_norm_add_norm_sub' (z n s) (z n 0)
    have h4 : layBound h * (s - 0) ≤ layBound h * t :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) (layBound_nonneg h)
    rw [h0 n] at h1 h3
    linarith
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Layers h) (‖w‖ + layBound h * t)).exists_bound_of_continuousOn
    (continuous_rateOne M).continuousOn
  have h1 : Tendsto (fun n => ∫ s in (0 : ℝ)..t, rateOne M (z (φ n) s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, rateOne M (Y s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => ?_
      rw [uIoc_of_le ht]
      exact (((continuous_rateOne M).comp_continuousOn ((hs0 (φ n)).continuousOn ENNReal.top_ne_zero)).mono
        (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun n => Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      exact hB _ (mem_closedBall_zero_iff.2 (hbd _ s ⟨hs.1.le, hs.2⟩))
    · refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      exact ((continuous_rateOne M).tendsto (Y s)).comp (hlim s hs.1.le)
  have h2 : ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => pot M 1 (z (φ n) s)) atTop (𝓝 (pot M 1 (Y s))) := fun s hs =>
    ((continuous_pot_right M 1).tendsto (Y s)).comp (hlim s hs)
  refine le_of_tendsto_of_tendsto' h1 ((h2 t ht).sub (h2 0 le_rfl)) fun n => ?_
  refine le_trans ?_ (((hG (φ n)).energy (hp (φ n))).2 t ht)
  refine intervalIntegral.integral_mono_on ht ?_ (((hG (φ n)).speed (hp (φ n))).intervalIntegrable_rate (hp (φ n)) M 1 le_rfl ht) fun s _ =>
    Finset.sum_le_sum fun l _ => sval_le_dnorm (hp (φ n)) _ 0
  exact (((continuous_rateOne M).comp_continuousOn ((hs0 (φ n)).continuousOn ENNReal.top_ne_zero)).mono fun _ hx =>
    (le_min le_rfl ht).trans hx.1).intervalIntegrable

end SchattenPDeepLinearCriticalExponents
