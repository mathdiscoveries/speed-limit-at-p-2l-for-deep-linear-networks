/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Regular
public import SchattenPDeepLinearCriticalExponents.Sweep

/-!
# Good solutions from almost every start

Two consequences of the volume-preserving scheme that replace Lemma 5 of the written proof, for the
early flow and `1 < p < ∞`. If `g ≥ 0` is a continuous function, possibly with the value `∞`, with a
finite integral over every ball, then from almost every start, for every time `N`, some solution has
a finite integral of `g` over `[0, N]`. If `A` is a null set and `T ≥ 0`, then from almost every
start for which all solutions agree at the time `T`, they are not in `A` at this time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The step sizes of the scheme. -/
def stp (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem stp_pos (n : ℕ) : 0 < stp n := Nat.one_div_pos_of_nat

theorem stp_tendsto : Tendsto stp atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The curves of the scheme, with sweeps as steps. -/
def sweepCurve (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (n : ℕ) (w : Layers h) (t : ℝ) : Layers h :=
  stepCurve (stp n) (sweepDir p M (stp n)) w t

/-- `scheme_limit` for the volume-preserving sweeps. -/
theorem sweep_limit {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    (w : Layers h) : ∃ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ ∧ GFlow p M 0 Y ∧ Y 0 = w ∧
      ∀ t, 0 ≤ t → Tendsto (fun n => sweepCurve p M (ψ (φ n)) w t) atTop (𝓝 (Y t)) := by
  obtain ⟨φ, Y, h1, h2, h3, h4⟩ := scheme_limit (coe_gt hp) M 0 (d := fun n => stp (ψ n)) (fun n => stp_pos _)
    (stp_tendsto.comp hψ) (X := fun n => sweepDir p M (stp (ψ n))) (fun n x l => sweepDir_le (coe_gt hp) M _ x l) (by
      intro R η hη
      obtain ⟨d₀, hd₀, h1⟩ := sweep_approx hp M R η hη
      filter_upwards [(stp_tendsto.comp hψ).eventually (Iio_mem_nhds hd₀)] with n hn x hx
      exact h1 _ (stp_pos _).le (le_of_lt hn) x hx) (w := fun _ => w) tendsto_const_nhds
  exact ⟨φ, Y, h1, h2, h3, fun t ht => (h4 t).tendsto_at ⟨ht, le_rfl⟩⟩

theorem sweepCurve_apply (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (n : ℕ) (w : Layers h) (t : ℝ) :
    sweepCurve p M n w t = orbit (stp n) (sweepDir p M (stp n)) w ⌊t / stp n⌋₊ := rfl

theorem measurable_sweepCurve {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (n : ℕ) :
    Measurable fun q : Layers h × ℝ => sweepCurve p M n q.1 q.2 := by
  have h1 : Measurable fun q : Layers h × ℕ => orbit (stp n) (sweepDir p M (stp n)) q.1 q.2 :=
    measurable_from_prod_countable_left fun k => (measurePreserving_orbit hp M (stp n) k).measurable
  have h2 : Measurable fun q : Layers h × ℝ => (q.1, ⌊q.2 / stp n⌋₊) :=
    measurable_fst.prodMk (Nat.measurable_floor.comp (measurable_snd.div_const _))
  exact h1.comp h2

theorem sweepCurve_norm {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (n : ℕ) (w : Layers h) {t : ℝ}
    (ht : 0 ≤ t) : ‖sweepCurve p M n w t‖ ≤ ‖w‖ + layBound h * (t + 1) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp)).ne'
  have h1 : ∀ l, schatten p (lay (sweepCurve p M n w t - w) l) ≤ t + 1 := by
    intro l
    have := stepCurve_near (coe_gt hp) (stp_pos n) (sweepDir_le (coe_gt hp) M (stp n)) w le_rfl ht l
    rw [stepCurve_zero] at this
    refine this.trans ?_
    have h2 : stp n ≤ 1 := by
      rw [stp, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have h2 := norm_le_of_schatten hp0 (by linarith) h1
  have h3 : ‖sweepCurve p M n w t‖ ≤ ‖w‖ + ‖sweepCurve p M n w t - w‖ := by simpa using norm_add_le w (sweepCurve p M n w t - w)
  linarith

/-- **Good solutions.** With `lintegral_npow_layers` this replaces Lemma 5 of the written proof. -/
theorem exists_good_solution {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {g : Layers h → ℝ≥0∞}
    (hg : Continuous g) (hint : ∀ R, ∫⁻ W in Metric.closedBall (0 : Layers h) R, g W ≠ ∞) :
    ∀ᵐ w : Layers h, ∀ N : ℕ, ∃ Y : ℝ → Layers h, GFlow p M 0 Y ∧ Y 0 = w ∧ ∫⁻ t in Icc (0 : ℝ) N, g (Y t) ≠ ∞ := by
  rw [ae_all_iff]
  intro N
  have hball : ∀ R : ℕ, ∀ᵐ w ∂(volume.restrict (Metric.closedBall (0 : Layers h) R)),
      liminf (fun n => ∫⁻ t in Icc (0 : ℝ) N, g (sweepCurve p M n w t)) atTop < ∞ := by
    intro R
    have hm : ∀ n, Measurable fun q : Layers h × ℝ => g (sweepCurve p M n q.1 q.2) := fun n => hg.measurable.comp (measurable_sweepCurve hp M n)
    have hm1 : ∀ n, Measurable fun w : Layers h => ∫⁻ t in Icc (0 : ℝ) N, g (sweepCurve p M n w t) := fun n =>
      Measurable.lintegral_prod_right' (hm n)
    refine ae_lt_top (Measurable.liminf hm1) ?_
    set R' : ℝ := R + layBound h * (N + 1) with hR'
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (hint R') (ENNReal.natCast_ne_top N)) ?_
    refine (lintegral_liminf_le hm1).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [lintegral_lintegral_swap (hm n).aemeasurable]
    calc ∫⁻ t in Icc (0 : ℝ) N, ∫⁻ w in Metric.closedBall (0 : Layers h) R, g (sweepCurve p M n w t)
        ≤ ∫⁻ t in Icc (0 : ℝ) N, ∫⁻ W in Metric.closedBall (0 : Layers h) R', g W := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have hmp := measurePreserving_orbit hp M (stp n) ⌊t / stp n⌋₊ (h := h)
          rw [← hmp.setLIntegral_comp_preimage Metric.isClosed_closedBall.measurableSet hg.measurable]
          refine lintegral_mono_set fun w hw => ?_
          rw [mem_closedBall_zero_iff] at hw
          have h1 := sweepCurve_norm hp M n w ht.1
          have h2 : layBound h * (t + 1) ≤ layBound h * (N + 1) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (layBound_nonneg h)
          refine mem_closedBall_zero_iff.2 (?_ : ‖sweepCurve p M n w t‖ ≤ R')
          linarith
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]; simp
  have hall : ∀ᵐ w : Layers h, liminf (fun n => ∫⁻ t in Icc (0 : ℝ) N, g (sweepCurve p M n w t)) atTop < ∞ := by
    have h1 : (⋃ R : ℕ, Metric.closedBall (0 : Layers h) R) = univ := by
      rw [eq_univ_iff_forall]
      intro x
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact mem_iUnion.2 ⟨n, by simpa using hn⟩
    rw [← Measure.restrict_univ (μ := (volume : Measure (Layers h))), ← h1, ae_restrict_iUnion_iff]
    exact hball
  filter_upwards [hall] with w hw
  obtain ⟨K, hK1, hK2⟩ := exists_between hw
  have hfreq : ∃ᶠ n in atTop, ∫⁻ t in Icc (0 : ℝ) N, g (sweepCurve p M n w t) < K := frequently_lt_of_liminf_lt (by isBoundedDefault) hK1
  obtain ⟨ψ, hψ, h1⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨φ, Y, hφ, hY, hY0, hlim⟩ := sweep_limit hp M hψ.tendsto_atTop w
  refine ⟨Y, hY, hY0, ne_top_of_le_ne_top hK2.ne ?_⟩
  calc ∫⁻ t in Icc (0 : ℝ) N, g (Y t) = ∫⁻ t in Icc (0 : ℝ) N, liminf (fun n => g (sweepCurve p M (ψ (φ n)) w t)) atTop := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        exact (((hg.tendsto _).comp (hlim t ht.1)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ t in Icc (0 : ℝ) N, g (sweepCurve p M (ψ (φ n)) w t)) atTop :=
        lintegral_liminf_le fun n => (hg.measurable.comp (measurable_sweepCurve hp M _)).comp (measurable_const.prodMk measurable_id)
    _ ≤ K := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (h1 (φ n)).le

/-- **Preimages of null sets.** This replaces the statement on the flow map in Lemma 5 of the written
proof. -/
theorem pullback_null {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {A : Set (Layers h)}
    (hA : volume A = 0) {T : ℝ} (hT : 0 ≤ T) : ∀ᵐ w : Layers h,
      (∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w → Y' 0 = w → Y T = Y' T) →
        ∀ Y : ℝ → Layers h, GFlow p M 0 Y → Y 0 = w → Y T ∉ A := by
  rw [ae_iff]
  set B := {w : Layers h | ¬ ((∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w → Y' 0 = w → Y T = Y' T) →
        ∀ Y : ℝ → Layers h, GFlow p M 0 Y → Y 0 = w → Y T ∉ A)} with hB
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  have := haar_layers h
  have hreg : (volume : Measure (Layers h)).OuterRegular :=
    (Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (X := Layers h) volume).toOuterRegular
  obtain ⟨O, hAO, hO, hOε⟩ := A.exists_isOpen_lt_of_lt (μ := volume) ε (by rw [hA]; exact_mod_cast hε)
  set E : ℕ → Set (Layers h) := fun n => {w | sweepCurve p M n w T ∈ O} with hE
  have hEm : ∀ n, volume (E n) = volume O := fun n =>
    (measurePreserving_orbit hp M (stp n) ⌊T / stp n⌋₊ (h := h)).measure_preimage hO.measurableSet.nullMeasurableSet
  have hsub : B ⊆ ⋃ N : ℕ, ⋂ n ≥ N, E n := by
    intro w hw
    simp only [hB, mem_ofPred_eq] at hw
    push Not at hw
    obtain ⟨huniq, Y, hY, hY0, hYA⟩ := hw
    have hlim : Tendsto (fun n => sweepCurve p M n w T) atTop (𝓝 (Y T)) := by
      refine tendsto_of_subseq_tendsto fun ns hns => ?_
      obtain ⟨φ, Y', hφ, hY', hY'0, h1⟩ := sweep_limit hp M hns w
      refine ⟨φ, ?_⟩
      rw [huniq Y Y' hY hY' hY0 hY'0]
      exact h1 T hT
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (hO.mem_nhds (hAO hYA)))
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩
  rw [zero_add]
  refine (measure_mono hsub).trans ?_
  have hmono : Monotone fun N : ℕ => ⋂ n ≥ N, E n := by
    intro a b hab x hx
    exact mem_iInter₂.2 fun n hn => mem_iInter₂.1 hx n (hab.trans hn)
  rw [hmono.measure_iUnion]
  refine iSup_le fun N => ?_
  refine (measure_mono (iInter₂_subset N le_rfl)).trans ?_
  rw [hEm]; exact hOε.le

end

end SchattenPDeepLinearCriticalExponents
