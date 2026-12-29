/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Scalar
public import Mathlib.Tactic.FieldSimp

/-!
# Objects for the tests

For the scalar network of `Scalar.lean`: distances, alignment, the solutions that stay at zero, the
straight line from the start `(1, 1)`, and the number `R(p, 2, 1) = 1` for every `p` with `p / 2 ≠ 0`.
Also a singular value decomposition of rank two with distinct singular values.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenPDeepLinearCriticalExponents

/-- The widths `2, 2, 2`. -/
abbrev twos : Fin (2 + 1) → ℕ := fun _ => 2

/-- The target `diag(2, 1)`. -/
abbrev diagTarget : Matrix (Fin (twos (Fin.last 2))) (Fin (twos 0)) ℝ :=
  (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ)

theorem diagTarget_svd : IsCompactSVD diagTarget (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 1]
    (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨by simp, by simp, ?_, ?_, by simp⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp

theorem unitTarget_svd : IsCompactSVD unitTarget (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  ⟨by simp, by simp, fun _ _ _ => le_rfl, fun _ => one_pos, by simp⟩

theorem twos_frame : IsAlignedFrame (h := twos) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨fun _ => by simp, rfl, rfl⟩

theorem ones_frame : IsAlignedFrame (h := ones) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  ⟨fun _ => by simp, rfl, rfl⟩

theorem diagTarget_ne_zero : diagTarget ≠ 0 := fun H => by
  have := congrFun (congrFun H 0) 0
  simp at this

theorem diagTarget_rank_le (k : Fin (2 + 1)) : diagTarget.rank ≤ twos k :=
  (Matrix.rank_le_width diagTarget)

theorem diagLayers_ones (w : Fin 2 → Fin 1 → ℝ) :
    diagLayers (h := ones) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) w = pair (w 0 0) (w 1 0) := by
  rw [eq_pair (diagLayers (h := ones) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) w)]
  simp [diagLayers]

theorem dist_pair_lt {a b c d r : ℝ} (hr : 0 < r) :
    dist (pair a b) (pair c d) < r ↔ |a - c| < r ∧ |b - d| < r := by
  rw [dist_pi_lt_iff hr]
  refine ⟨fun H => ⟨?_, ?_⟩, fun H l => (dist_pi_lt_iff hr).2 fun i => (dist_pi_lt_iff hr).2 fun j => ?_⟩
  · exact (dist_pi_lt_iff hr).1 ((dist_pi_lt_iff hr).1 (H 0) 0) 0
  · exact (dist_pi_lt_iff hr).1 ((dist_pi_lt_iff hr).1 (H 1) 0) 0
  · fin_cases l
    · exact H.1
    · exact H.2

theorem unitTarget_apply (i : Fin (ones (Fin.last 2))) (j : Fin (ones 0)) : unitTarget i j = 1 := by
  fin_cases i
  fin_cases j
  simp

theorem residual_ones {p : ℝ≥0∞} (hp : p ≠ 0) (W : Layers ones) :
    schatten p (unitTarget - net W) = |1 - W 1 0 0 * W 0 0 0| := by
  rw [schatten_ones hp, Matrix.sub_apply, net_apply, unitTarget_apply]

theorem norm_unitTarget {p : ℝ≥0∞} (hp : p ≠ 0) : schatten p unitTarget = 1 := by
  rw [schatten_ones hp, unitTarget_apply, abs_one]

theorem lineDist_ones (W : ℝ → Layers ones) (t : ℝ) :
    lineDist unitTarget W t = |W t 1 0 0 * W t 0 0 0 - min 1 (t ^ 2)| := by
  rw [lineDist, schatten_ones two_ne_zero, schatten_ones two_ne_zero, Matrix.sub_apply, net_apply]
  simp

theorem loss_ones (W : Layers ones) : loss unitTarget W = (1 - W 1 0 0 * W 0 0 0) ^ 2 / 2 := by
  rw [loss, residual_ones two_ne_zero, sq_abs]

theorem align_ones {p : ℝ≥0∞} (hp : p ≠ 0) (W : Layers ones) :
    align p unitTarget W = W 1 0 0 * W 0 0 0 / (|W 0 0 0| * |W 1 0 0|) := by
  rw [align, frob_ones, net_apply, Fin.prod_univ_two, schatten_layer hp, schatten_layer hp]
  simp

theorem align_ones_le {p : ℝ≥0∞} (hp : p ≠ 0) (W : Layers ones) : align p unitTarget W ≤ 1 := by
  rw [align_ones hp]
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [mul_comm, ← abs_mul]
  exact le_abs_self _

theorem align_ones_pos {p : ℝ≥0∞} (hp : p ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    align p unitTarget (pair a b) = 1 := by
  rw [align_ones hp, pair_zero, pair_one, abs_of_pos ha, abs_of_pos hb, mul_comm]
  exact div_self (by positivity)

theorem alignMax_ones (p : ℝ≥0) : alignMax 2 p (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  rw [alignMax, Matrix.rank_one, Fintype.card_fin, Finset.sum_range_one, sval_one]
  simp

/-- Some time satisfies a property that holds at almost every time. -/
theorem exists_time {P : ℝ → Prop} (H : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), P t) : ∃ t, P t := by
  have : (ae (volume.restrict (Ici (0 : ℝ)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ici]
    exact ENNReal.top_ne_zero
  exact H.exists

/-- At zero weights every gradient vanishes, so staying there is a solution. -/
theorem steepest_at_zero {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) (t : ℝ) (l : Fin 2) :
    IsSteepest p (c • unitTarget) (pair 0 0) l (velocity (fun _ => pair 0 0) t l) := by
  rw [velocity_pair (fun _ => 0) (fun _ => 0), scalar_isSteepest_iff hp]
  refine ⟨?_, fun y _ => ?_⟩ <;> fin_cases l <;> simp [pair]

theorem flow_zero {p : ℝ≥0∞} (hp : p ≠ 0) : Flow p unitTarget (fun _ => pair 0 0) :=
  ⟨isPath_pair (LipschitzWith.const' 0) (LipschitzWith.const' 0), Eventually.of_forall fun t l => by
    rw [unitTarget_sub_net]
    exact steepest_at_zero hp _ t l⟩

theorem earlyFlow_zero {p : ℝ≥0∞} (hp : p ≠ 0) : EarlyFlow p unitTarget (fun _ => pair 0 0) :=
  ⟨isPath_pair (LipschitzWith.const' 0) (LipschitzWith.const' 0), Eventually.of_forall fun t l => by
    simpa only [one_smul] using steepest_at_zero hp 1 t l⟩

theorem line_bound {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) :
    |min ((ε + t) ^ 2) 1 - min 1 (t ^ 2)| ≤ 3 * ε := by
  have h1 : t ^ 2 ≤ (ε + t) ^ 2 := by nlinarith
  rw [min_comm 1, abs_of_nonneg (sub_nonneg.2 (min_le_min_right 1 h1))]
  rcases le_total (t ^ 2) 1 with h | h
  · rw [min_eq_left h]
    have : t ≤ 1 := by nlinarith
    have h2 := min_le_left ((ε + t) ^ 2) 1
    nlinarith
  · rw [min_eq_right h]
    have h2 := min_le_right ((ε + t) ^ 2) 1
    linarith

theorem followsLine_ones {p : ℝ≥0∞} (hp : p ≠ 0) : FollowsLine p unitTarget (pair 1 1) := by
  intro η hη
  refine ⟨min 1 (η / 3), by positivity, fun ε hε W hW h0 t ht => ?_⟩
  have h1 := hε.2.trans_le (min_le_left _ _)
  have h2 := hε.2.trans_le (min_le_right _ _)
  rw [smul_pair, mul_one] at h0
  rw [lineDist_ones, flow_product hp hW hε.1 h1 h0 ht]
  linarith [line_bound hε.1 h1 ht]

theorem lossFollowsLine_ones {p : ℝ≥0∞} (hp : p ≠ 0) : LossFollowsLine p unitTarget (pair 1 1) := by
  intro η hη
  refine ⟨min 1 (η / 3), by positivity, fun ε hε W hW h0 t ht => ?_⟩
  have h1 := hε.2.trans_le (min_le_left _ _)
  have h2 := hε.2.trans_le (min_le_right _ _)
  rw [smul_pair, mul_one] at h0
  rw [loss_ones, flow_product hp hW hε.1 h1 h0 ht, norm_unitTarget two_ne_zero]
  have e1 : max 0 (1 - t ^ 2) = 1 - min 1 (t ^ 2) := by
    rcases le_total (t ^ 2) 1 with h | h
    · rw [min_eq_right h, max_eq_right (by linarith)]
    · rw [min_eq_left h, max_eq_left (by linarith), sub_self]
  rw [e1]
  have hb := line_bound hε.1 h1 ht
  have x0 : 0 ≤ min ((ε + t) ^ 2) 1 := le_min (by positivity) zero_le_one
  have x1 := min_le_right ((ε + t) ^ 2) (1 : ℝ)
  have y0 : 0 ≤ min 1 (t ^ 2) := le_min zero_le_one (by positivity)
  have y1 := min_le_left (1 : ℝ) (t ^ 2)
  generalize min ((ε + t) ^ 2) 1 = x at *
  generalize min 1 (t ^ 2) = y at *
  have e2 : (1 - x) ^ 2 / 2 - (1 - y) ^ 2 / 2 = (x - y) * ((x + y - 2) / 2) := by ring
  rw [e2, abs_mul]
  have h3 : |(x + y - 2) / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |x - y| * |(x + y - 2) / 2| ≤ |x - y| * 1 := by gcongr
    _ ≤ η := by linarith

/-- The hitting time of the target itself from the start `(1/2, 1/2)`. -/
theorem hittingTime_half {p : ℝ≥0∞} (hp : p ≠ 0) :
    hittingTime p unitTarget (1 / 2) 0 (pair 1 1) = ENNReal.ofReal (1 / 2) := by
  have hs : (1 / 2 : ℝ) • pair 1 1 = pair (1 / 2) (1 / 2) := by rw [smul_pair, mul_one]
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le _ (iInf_le_of_le ⟨flow_pair hp (a := 1 / 2) (by norm_num), ?_⟩
      (iInf_le_of_le (1 / 2 : ℝ).toNNReal (iInf_le_of_le ?_ le_rfl)))
    · rw [hs]
      norm_num
    · rw [Real.coe_toNNReal _ (by norm_num), residual_ones two_ne_zero, pair_zero, pair_one]
      norm_num
  · refine le_iInf fun W => le_iInf fun hW => le_iInf fun t => le_iInf fun ht => ?_
    rw [residual_ones two_ne_zero, zero_mul,
      flow_product hp hW.1 (by norm_num) (by norm_num) (hW.2.trans hs) t.coe_nonneg] at ht
    have h1 := abs_nonpos_iff.1 ht
    have h2 : (1 : ℝ) ≤ (1 / 2 + t) ^ 2 := by
      have := min_le_left ((1 / 2 + (t : ℝ)) ^ 2) 1
      linarith
    have h3 : (1 / 2 : ℝ) ≤ t := by nlinarith [t.coe_nonneg]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h3

theorem speedLimit_entry {p : ℝ≥0∞} (hp : p / 2 ≠ 0) (A : Matrix (Fin 1) (Fin 1) ℝ) :
    speedLimit 2 p A = √|A 0 0| := by
  rw [speedLimit, Real.sqrt_eq_rpow, Nat.cast_ofNat, schatten_one hp]
  norm_num

/-- The infimum of the hitting times over all starts in the unit ball. -/
theorem hitting_bounds {p : ℝ≥0∞} (hp : p ≠ 0) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    ENNReal.ofReal (√(1 - δ) - ε) ≤
      ⨅ (Wbar : Layers ones) (_ : UnitStart p Wbar), hittingTime p unitTarget ε δ Wbar ∧
    ⨅ (Wbar : Layers ones) (_ : UnitStart p Wbar), hittingTime p unitTarget ε δ Wbar ≤ 1 := by
  constructor
  · refine le_iInf fun Wbar => le_iInf fun hbar => le_iInf fun W => le_iInf fun hW => le_iInf fun t =>
      le_iInf fun ht => ?_
    have hsp : ∀ l : Fin 2, |W t l 0 0| ≤ ε + t := fun l => by
      have hb := hbar l
      rw [schatten_layer hp] at hb
      have h0 : W 0 l 0 0 = ε * Wbar l 0 0 := by rw [hW.2]; rfl
      have h1 : |W 0 l 0 0| ≤ ε := by
        rw [h0, abs_mul, abs_of_pos hε]
        exact mul_le_of_le_one_right hε.le hb
      have up := speed_le hp hW.1.1 hW.1.2 l t.coe_nonneg
      have lo := (hW.1.1.entry l 0 0).sub_ge (c := -1) le_rfl t.coe_nonneg (by
        filter_upwards [hW.1.2] with r hr _
        have h1 := (hr l).1
        rw [schatten_layer hp] at h1
        exact (abs_le.1 h1).1)
      have := abs_le.1 h1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [residual_ones two_ne_zero, norm_unitTarget two_ne_zero, mul_one] at ht
    have hP : W t 1 0 0 * W t 0 0 0 ≤ (ε + t) ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, sq]
      exact mul_le_mul (hsp 1) (hsp 0) (abs_nonneg _) (add_nonneg hε.le t.coe_nonneg)
    have h1 : 1 - δ ≤ (ε + t) ^ 2 := by have := (abs_le.1 ht).2; linarith
    have h2 : √(1 - δ) ≤ ε + t := Real.sqrt_le_iff.2 ⟨add_nonneg hε.le t.coe_nonneg, h1⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine iInf_le_of_le (pair 1 1) (iInf_le_of_le (fun l => ?_) (iInf_le_of_le _
      (iInf_le_of_le ⟨flow_pair hp hε.le, ?_⟩ (iInf_le_of_le 1 (iInf_le_of_le ?_ ?_)))))
    · rw [schatten_layer hp]
      fin_cases l <;> simp [pair]
    · rw [smul_pair, mul_one, add_zero, min_eq_left hε1.le]
    · have hv : min (ε + ((1 : ℝ≥0) : ℝ)) 1 = 1 := min_eq_right (by rw [NNReal.coe_one]; linarith)
      rw [hv, residual_ones two_ne_zero, norm_unitTarget two_ne_zero, pair_zero, pair_one]
      simp [hδ.le]
    · simp

theorem liminf_le_one {f : ℝ → ℝ≥0∞} {F : Filter ℝ} [F.NeBot] (H : ∀ᶠ x in F, f x ≤ 1) :
    liminf f F ≤ 1 := by
  have h1 : liminf f F ≤ liminf (fun _ => (1 : ℝ≥0∞)) F := liminf_le_liminf H
  rwa [liminf_const] at h1

theorem attainmentRatio_ones {p : ℝ≥0∞} (hp : p ≠ 0) (hp2 : p / 2 ≠ 0) :
    attainmentRatio p unitTarget = 1 := by
  have hT : ENNReal.ofReal (speedLimit 2 p unitTarget) = 1 := by
    rw [speedLimit_entry hp2]
    simp
  unfold attainmentRatio
  rw [hT]
  simp only [div_one]
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using hε
  have lower : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal √(1 - δ) ≤ liminf (fun ε : ℝ =>
      ⨅ (Wbar : Layers ones) (_ : UnitStart p Wbar), hittingTime p unitTarget ε δ Wbar) (𝓝[>] 0) := by
    intro δ hδ
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (√(1 - δ) - ε)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal √(1 - δ))) := by
      have h1 : Tendsto (fun ε : ℝ => √(1 - δ) - ε) (𝓝[>] 0) (𝓝 (√(1 - δ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [sub_zero] at h1
      exact ENNReal.tendsto_ofReal h1
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hsmall] with ε hε using (hitting_bounds hp hε.1 hε.2 hδ).1
  have upper : ∀ δ : ℝ, 0 < δ → liminf (fun ε : ℝ =>
      ⨅ (Wbar : Layers ones) (_ : UnitStart p Wbar), hittingTime p unitTarget ε δ Wbar) (𝓝[>] 0) ≤ 1 := by
    intro δ hδ
    refine liminf_le_one ?_
    filter_upwards [hsmall] with ε hε using (hitting_bounds hp hε.1 hε.2 hδ).2
  refine le_antisymm ?_ ?_
  · refine liminf_le_one ?_
    filter_upwards [hsmall] with δ hδ using upper δ hδ.1
  · have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal √(1 - δ)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun δ : ℝ => √(1 - δ)) (𝓝 0) (𝓝 √(1 - 0)) :=
        ((continuous_const.sub continuous_id).sqrt).tendsto 0
      rw [sub_zero, Real.sqrt_one] at h1
      have h2 := ENNReal.tendsto_ofReal (h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      rwa [ENNReal.ofReal_one] at h2
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hsmall] with δ hδ using lower δ hδ.1

theorem direction_pair {t : ℝ} (c a b : ℝ) : c • pair (a + t) (b + t) = pair (c * (a + t)) (c * (b + t)) :=
  smul_pair _ _ _

theorem stable_ones {p : ℝ≥0∞} (hp : p ≠ 0) : IsStableDirection p unitTarget {pair 1 1} := by
  intro O hO hS
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ (hS rfl)
  refine ⟨Metric.ball (pair 1 1) (min r 1), Metric.isOpen_ball, by simp [hr], fun W hW h0 t ht => ?_⟩
  apply hball
  rw [Metric.mem_ball, eq_pair (W 0), dist_pair_lt (by positivity)] at h0
  have a0 := abs_lt.1 (h0.1.trans_le (min_le_right _ _))
  have b0 := abs_lt.1 (h0.2.trans_le (min_le_right _ _))
  rw [earlyFlow_unique hp hW (by linarith) (by linarith) (eq_pair (W 0)) ht, direction_pair,
    Metric.mem_ball, dist_pair_lt hr]
  have key : ∀ x : ℝ, |x - 1| < min r 1 → |(1 + t)⁻¹ * (x + t) - 1| < r := fun x hx => by
    have h1 : (1 + t)⁻¹ * (x + t) - 1 = (x - 1) / (1 + t) := by field_simp; ring
    rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t)]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans_lt (hx.trans_le (min_le_left _ _))
  exact ⟨key _ h0.1, key _ h0.2⟩

theorem approaches_ones {p : ℝ≥0∞} (hp : p ≠ 0) {W : ℝ → Layers ones} (hW : EarlyFlow p unitTarget W)
    (ha : 0 < W 0 0 0 0) (hb : 0 < W 0 1 0 0) : Approaches (fun t => t⁻¹ • W t) {pair 1 1} := by
  intro O hO hS
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ (hS rfl)
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (W 0 0 0 0 / r),
    eventually_gt_atTop (W 0 1 0 0 / r)] with t ht h1 h2
  apply hball
  rw [earlyFlow_unique hp hW ha hb (eq_pair (W 0)) ht.le, direction_pair, Metric.mem_ball, dist_pair_lt hr]
  have key : ∀ x : ℝ, 0 < x → x / r < t → |t⁻¹ * (x + t) - 1| < r := fun x hx hxt => by
    have h1 : t⁻¹ * (x + t) - 1 = x / t := by field_simp; ring
    rw [h1, abs_of_pos (by positivity), div_lt_iff₀ ht, mul_comm]
    exact (div_lt_iff₀ hr).1 hxt
  exact ⟨key _ ha h1, key _ hb h2⟩

theorem not_stable_zero {p : ℝ≥0∞} (hp : p ≠ 0) : ¬ IsStableDirection p unitTarget {pair 0 0} := by
  intro H
  obtain ⟨O', hO', hS, HW⟩ := H (Metric.ball (pair 0 0) (1 / 2)) Metric.isOpen_ball (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO' _ (hS rfl)
  have hstart : pair (r / 2) (r / 2) ∈ O' := hball (by
    rw [Metric.mem_ball, dist_pair_lt hr, sub_zero, abs_of_pos (half_pos hr)]
    exact ⟨half_lt_self hr, half_lt_self hr⟩)
  have h1 := HW _ (earlyFlow_pair hp (half_pos hr) (half_pos hr)) (by simpa using hstart) 1 zero_le_one
  rw [direction_pair, Metric.mem_ball, dist_pair_lt (by norm_num)] at h1
  have h2 := (abs_lt.1 h1.1).2
  norm_num at h2
  linarith

theorem critical_ones {p : ℝ≥0∞} (hp : p ≠ 0) : pair 1 1 ∈ criticalSet p unitTarget := by
  intro l
  refine ⟨⟨fun _ _ => 1, ?_⟩, ?_⟩
  · rw [← one_smul ℝ unitTarget]
    fin_cases l
    · simp only [Fin.zero_eta, layerPairing_zero, pair_one]
      norm_num
    · simp only [Fin.mk_one, layerPairing_one, pair_zero]
      norm_num
  · rw [← one_smul ℝ unitTarget, scalar_isSteepest_iff hp]
    fin_cases l
    · exact ⟨by simp [pair_zero], fun y hy => steepest_one zero_le_one zero_le_one y hy⟩
    · exact ⟨by simp [pair_one], fun y hy => steepest_one zero_le_one zero_le_one y hy⟩

theorem zero_not_critical {p : ℝ≥0∞} : pair 0 0 ∉ criticalSet p unitTarget := fun H => by
  obtain ⟨X, hX⟩ := (H 0).1
  apply hX
  rw [← one_smul ℝ unitTarget, layerPairing_zero]
  simp [pair_one]

end SchattenPDeepLinearCriticalExponents
