/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Prod
public import SchattenPDeepLinearCriticalExponents.AffineIntegrable
public import SchattenPDeepLinearCriticalExponents.Scheme
public import SchattenPDeepLinearCriticalExponents.EarlyMonotone

/-!
# Volume-preserving sweeps

For `1 < p < ∞`, a step of the early flow in which the layers move one after the other. Each layer
moves by its steepest direction, which does not depend on this layer, so the step preserves volume;
for small steps it is an almost steepest step on every bounded set of weights. This is used in place
of the flow map of Section 4 of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {m n : ℕ}

theorem isCompact_ball {p : ℝ≥0∞} (hp0 : p ≠ 0) : IsCompact {X : Matrix (Fin m) (Fin n) ℝ | schatten p X ≤ 1} := by
  have hc : IsClosed {X : Matrix (Fin m) (Fin n) ℝ | schatten p X ≤ 1} := isClosed_le (continuous_schatten hp0) continuous_const
  have h1 : IsCompact (Set.pi univ fun _ : Fin m => Set.pi univ fun _ : Fin n => Icc (-(√n * 1)) (√n * 1)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine h1.of_isClosed_subset hc fun X hX i _ j _ => ?_
  have h2 := (abs_entry_le hp0 X i j).trans (mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _))
  exact abs_le.1 h2

theorem isClosed_steepest {p : ℝ≥0∞} (hp1 : 1 < p) :
    IsClosed {q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ | dnorm p q.1 ≤ frob q.1 q.2} :=
  isClosed_le ((continuous_dnorm hp1).comp continuous_fst) continuous_frob

/-- Needed for the measurability of the sweeps. -/
theorem continuousOn_sdir {p : ℝ≥0} (hp : 1 < p) : ContinuousOn (fun G : Matrix (Fin m) (Fin n) ℝ => sdir p G) {0}ᶜ := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hfc : FirstCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin n → ℝ))
  intro G hG
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_seq_tendsto]
  intro x hx
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hbd : ∀ k, sdir p (x (ns k)) ∈ {X : Matrix (Fin m) (Fin n) ℝ | schatten p X ≤ 1} := fun k => (sdir_spec hp1 _).1
  have hcomp := isCompact_ball (m := m) (n := n) hp0
  obtain ⟨X, hX, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hbd
  refine ⟨φ, ?_⟩
  have hx' : Tendsto (fun k => x (ns (φ k))) atTop (𝓝 G) := hx.comp (hns.comp hφ.tendsto_atTop)
  have h3 : dnorm p G ≤ frob G X := by
    have h4 : Tendsto (fun k => (x (ns (φ k)), sdir p (x (ns (φ k))))) atTop (𝓝 (G, X)) := hx'.prodMk_nhds hlim
    have h5 : ∀ H : Matrix (Fin m) (Fin n) ℝ, (H, sdir p H) ∈ {q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ | dnorm p q.1 ≤ frob q.1 q.2} :=
      fun H => (sdir_spec hp1 H).2.ge
    have h6 := (isClosed_steepest (m := m) (n := n) hp1).mem_of_tendsto h4 (Eventually.of_forall fun k => h5 (x (ns (φ k))))
    exact h6
  have h6 : X = sdir p G := eq_sdir hp1 ENNReal.coe_ne_top hG hX h3
  rw [← h6]
  exact hlim

theorem measurable_sdir {p : ℝ≥0} (hp : 1 < p) : Measurable fun G : Matrix (Fin m) (Fin n) ℝ => sdir p G := by
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  exact continuousOn_sdir hp

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The gradient of layer `l` does not depend on layer `l`; this is (4.1) of the written proof. -/
theorem grad_update (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L)
    (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) : grad R (Function.update W l X) l = grad R W l := by
  have a : suf (Function.update W l X) l.succ = suf W l.succ := by
    refine suf_congr _ fun j hj => Function.update_of_ne ?_ _ _
    rintro rfl
    exact absurd hj (not_le.2 Fin.castSucc_lt_succ)
  have b : pre (Function.update W l X) l.castSucc = pre W l.castSucc := by
    refine pre_congr _ fun j hj => Function.update_of_ne ?_ _ _
    rintro rfl
    exact lt_irrefl _ hj
  rw [grad, grad, a, b]

/-- The steepest direction of layer `l`, as an element of the space of this layer. -/
def dirL (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    Fin (h l.succ) → Fin (h l.castSucc) → ℝ := sdir p (grad M W l)

/-- One substep of the sweep: layer `l` moves by `d` in its steepest direction. -/
def shear (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : ℝ) (l : Fin L) (W : Layers h) : Layers h :=
  Function.update W l (W l + d • dirL p M W l)

theorem measurable_grad (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (l : Fin L) : Measurable fun W : Layers h => grad M W l :=
  ((continuous_grad l).comp (continuous_const.prodMk continuous_id)).measurable

/-- The substep preserves volume because its displacement does not depend on the layer that moves. -/
theorem measurePreserving_shear {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : ℝ) (l : Fin L) :
    MeasurePreserving (shear p M d l) (volume : Measure (Layers h)) volume := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := l.pos; omega⟩
  set α : Fin (n + 1) → Type := fun l => Fin (h l.succ) → Fin (h l.castSucc) → ℝ with hα
  set e := MeasurableEquiv.piFinSuccAbove α l with he
  have h1 : MeasurePreserving e (volume : Measure (Layers h)) volume := volume_preserving_piFinSuccAbove α l
  set G : (∀ j, α (l.succAbove j)) → α l := fun y => dirL p M (e.symm (0, y)) l with hG
  have hGm : Measurable G := (measurable_sdir hp).comp ((measurable_grad M l).comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
  have h2 : MeasurePreserving (fun q : (∀ j, α (l.succAbove j)) × α l => (q.1, q.2 + d • G q.1)) (volume.prod volume) (volume.prod volume) := by
    have := haar_pi (n := h l.succ) (E := fun _ => Fin (h l.castSucc) → ℝ) fun _ => haar_pi fun _ => inferInstance
    refine MeasurePreserving.skew_product (g := fun a c => c + d • G a) (MeasurePreserving.id _) ?_ (Eventually.of_forall fun a => ?_)
    · exact measurable_snd.add ((hGm.comp measurable_fst).const_smul d)
    · exact (measurePreserving_add_right volume (d • G a)).map_eq
  have h3 : shear p M d l = e.symm ∘ Prod.swap ∘ (fun q : (∀ j, α (l.succAbove j)) × α l => (q.1, q.2 + d • G q.1)) ∘ Prod.swap ∘ e := by
    funext W
    have h4 : e.symm (0, (e W).2) = Function.update W l 0 := by
      rw [MeasurableEquiv.symm_apply_eq]
      ext1
      · change (0 : α l) = Function.update W l 0 l
        rw [Function.update_self]
      · funext j
        change W (l.succAbove j) = Function.update W l 0 (l.succAbove j)
        rw [Function.update_of_ne (Fin.succAbove_ne l j)]
    have h5 : G (e W).2 = dirL p M W l := by
      simp only [hG]; rw [h4, dirL, grad_update]; rfl
    change _ = e.symm ((e W).1 + d • G (e W).2, (e W).2)
    rw [h5, eq_comm, MeasurableEquiv.symm_apply_eq]
    ext1
    · change _ = Function.update W l _ l
      rw [Function.update_self]; rfl
    · funext j
      change W (l.succAbove j) = Function.update W l _ (l.succAbove j)
      rw [Function.update_of_ne (Fin.succAbove_ne l j)]
  rw [h3]
  exact (h1.symm e).comp (Measure.measurePreserving_swap.comp (h2.comp (Measure.measurePreserving_swap.comp h1)))

/-- The first `k` substeps of a sweep. -/
def sweepTo (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : ℝ) : ℕ → Layers h → Layers h
  | 0 => id
  | k + 1 => fun W => if hk : k < L then shear p M d ⟨k, hk⟩ (sweepTo p M d k W) else sweepTo p M d k W

theorem measurePreserving_sweepTo {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : ℝ) (k : ℕ) :
    MeasurePreserving (sweepTo p M d k) (volume : Measure (Layers h)) volume := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    by_cases hk : k < L
    · have : sweepTo p M d (k + 1) = shear p M d ⟨k, hk⟩ ∘ sweepTo p M d k := by
        funext W; simp only [sweepTo, hk, dite_true]; rfl
      rw [this]
      exact (measurePreserving_shear hp M d _).comp ih
    · have : sweepTo p M d (k + 1) = sweepTo p M d k := by
        funext W; simp only [sweepTo, hk, dite_false]
      rw [this]; exact ih

/-- The direction of a whole sweep. -/
def sweepDir (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : ℝ) (W : Layers h) : Layers h :=
  fun l => dirL p M (sweepTo p M d l W) l

theorem sweepTo_apply (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : ℝ) (W : Layers h) (k : ℕ) (l : Fin L) :
    sweepTo p M d k W l = if (l : ℕ) < k then W l + d • sweepDir p M d W l else W l := by
  induction k with
  | zero => simp [sweepTo]
  | succ k ih =>
    by_cases hk : k < L
    · have h1 : sweepTo p M d (k + 1) W = shear p M d ⟨k, hk⟩ (sweepTo p M d k W) := by simp only [sweepTo, hk, dite_true]
      rw [h1, shear]
      by_cases hl : l = ⟨k, hk⟩
      · subst hl
        rw [Function.update_self, ite_eq_left (Nat.lt_succ_self k)]
        rw [ih, ite_eq_right (lt_irrefl k)]
        rfl
      · rw [Function.update_of_ne hl, ih]
        have h2 : (l : ℕ) ≠ k := fun h => hl (Fin.ext h)
        by_cases h3 : (l : ℕ) < k
        · rw [ite_eq_left h3, ite_eq_left (by omega)]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]
    · have h1 : sweepTo p M d (k + 1) W = sweepTo p M d k W := by simp only [sweepTo, hk, dite_false]
      have := l.2
      rw [h1, ih, ite_eq_left (by omega), ite_eq_left (by omega)]

theorem sweep_eq (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : ℝ) (W : Layers h) :
    W + d • sweepDir p M d W = sweepTo p M d L W := by
  funext l
  rw [sweepTo_apply, ite_eq_left l.2]; rfl

/-- Used in the integral over all starts in `exists_good_solution`. -/
theorem measurePreserving_orbit {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : ℝ) (k : ℕ) :
    MeasurePreserving (fun W => orbit d (sweepDir p M d) W k) (volume : Measure (Layers h)) volume := by
  have h1 : MeasurePreserving (fun W : Layers h => W + d • sweepDir p M d W) volume volume := by
    simp only [sweep_eq]; exact measurePreserving_sweepTo hp M d L
  exact h1.iterate k

theorem sweepDir_le {p : ℝ≥0∞} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : ℝ) (W : Layers h) (l : Fin L) :
    schatten p (lay (sweepDir p M d W) l) ≤ 1 := (sdir_spec hp _).1

theorem grad_close {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (l : Fin L) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ > (0 : ℝ), ∀ x y : Layers h, ‖x‖ ≤ R → ‖y - x‖ ≤ d₀ → dnorm p (grad M x l - grad M y l) ≤ η := by
  have hp1 := coe_gt hp
  have cg : Continuous fun W : Layers h => grad M W l := by
    have h1 : Continuous fun W : Layers h => (M, W) := continuous_const.prodMk continuous_id
    have h2 := (continuous_grad (h := h) l).comp h1
    exact h2
  have hK := isCompact_closedBall (0 : Layers h) (R + 1)
  have ce : ∀ i j, UniformContinuousOn (fun W : Layers h => grad M W l i j) (Metric.closedBall (0 : Layers h) (R + 1)) := fun i j =>
    hK.uniformContinuousOn_of_continuous ((continuous_apply_apply i j).comp cg).continuousOn
  obtain ⟨ε, hε, h1⟩ : ∃ ε > (0 : ℝ), ∀ A : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ, (∀ i j, |A i j| < ε) → dnorm p A < η := by
    have h2 := (continuous_dnorm (m := h l.succ) (n := h l.castSucc) hp1).tendsto 0
    rw [(dnorm_eq_zero hp1).2 rfl] at h2
    have h3 : ∀ᶠ A : Fin (h l.succ) → Fin (h l.castSucc) → ℝ in 𝓝 0, dnorm p (Matrix.of A) < η := h2.eventually (Iio_mem_nhds hη)
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨ε, hε, fun A hA => h4 (y := A) ?_⟩
    refine (dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun j => ?_
    rw [Real.dist_eq]
    simpa using hA i j
  have h5 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i j, ∀ x ∈ Metric.closedBall (0 : Layers h) (R + 1), ∀ y ∈ Metric.closedBall (0 : Layers h) (R + 1),
      dist x y < d → dist (grad M x l i j) (grad M y l i j) < ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    obtain ⟨d, hd, h6⟩ := Metric.uniformContinuousOn_iff.1 (ce i j) ε hε
    filter_upwards [Ioo_mem_nhdsGT hd] with d' hd' x hx y hy hxy using h6 x hx y hy (hxy.trans hd'.2)
  obtain ⟨d, h6, hd⟩ := (h5.and self_mem_nhdsWithin).exists
  have hd0 : 0 < d := hd
  refine ⟨min (d / 2) 1, by positivity, fun x y hx hy => (h1 _ fun i j => ?_).le⟩
  have hx' : x ∈ Metric.closedBall (0 : Layers h) (R + 1) := by rw [mem_closedBall_zero_iff]; linarith
  have hy' : y ∈ Metric.closedBall (0 : Layers h) (R + 1) := by
    rw [mem_closedBall_zero_iff]
    have h7 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
    linarith [hy.trans (min_le_right _ _)]
  have h8 := h6 i j x hx' y hy' (by rw [dist_comm, dist_eq_norm]; linarith [hy.trans (min_le_left _ _)])
  rw [Real.dist_eq] at h8
  exact h8

/-- Lets `scheme_limit` apply to the sweeps. -/
theorem sweep_approx {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (R η : ℝ) (hη : 0 < η) :
    ∃ d₀ > (0 : ℝ), ∀ d, 0 ≤ d → d ≤ d₀ → ∀ x : Layers h, ‖x‖ ≤ R → rate p M 0 x - η ≤ dpot M 0 x (sweepDir p M d x) := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hB := layBound_nonneg h
  set η' := η / (2 * (L + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have key := fun l => grad_close hp M l R hη'0
  choose d₁ hd₁ h1 using key
  have hbound : ∀ d, 0 ≤ d → ∀ x : Layers h, ∀ k : ℕ, ‖sweepTo p M d k x - x‖ ≤ d * (layBound h * 1) := by
    intro d hd x k
    have h2 : ‖sweepDir p M d x‖ ≤ layBound h * 1 := norm_le_of_schatten hp0 zero_le_one (sweepDir_le hp1 M d x)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    rw [Pi.sub_apply, sweepTo_apply]
    split_ifs
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ l).trans h2) hd
    · rw [sub_self, norm_zero]; positivity
  obtain ⟨d₂, hd₂, h3⟩ : ∃ d₂ > (0 : ℝ), ∀ l, d₂ ≤ d₁ l := by
    rcases isEmpty_or_nonempty (Fin L) with hE | hE
    · exact ⟨1, one_pos, fun l => (hE.false l).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty d₁, (Finset.lt_inf'_iff _).2 fun l _ => hd₁ l, fun l => Finset.inf'_le _ (Finset.mem_univ l)⟩
  refine ⟨d₂ / (layBound h + 1), by positivity, fun d hd hdd x hx => ?_⟩
  have e : res M 0 x = M := by simp [res]
  rw [rate, dpot, e]
  have h4 : ∀ l : Fin L, dnorm p (grad M x l) - 2 * η' ≤ frob (grad M x l) (lay (sweepDir p M d x) l) := by
    intro l
    have h5 : ‖sweepTo p M d l x - x‖ ≤ d₁ l := by
      refine (hbound d hd x l).trans (le_trans ?_ (h3 l))
      have := (le_div_iff₀ (by positivity)).1 hdd
      nlinarith
    set y := sweepTo p M d l x with hy
    have h6 := h1 l x y hx h5
    have h7 : frob (grad M y l) (lay (sweepDir p M d x) l) = dnorm p (grad M y l) := (sdir_spec hp1 _).2
    have h8 := (frob_le_dnorm hp1 (grad M y l - grad M x l) (sweepDir_le hp1 M d x l))
    rw [frob_sub_left, h7] at h8
    have h9 : dnorm p (grad M y l - grad M x l) = dnorm p (grad M x l - grad M y l) := by rw [← dnorm_neg hp1, neg_sub]
    have h10 : dnorm p (grad M x l) ≤ dnorm p (grad M x l - grad M y l) + dnorm p (grad M y l) := by
      have := dnorm_add_le hp1 (grad M x l - grad M y l) (grad M y l)
      rwa [sub_add_cancel] at this
    linarith
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h4 l
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have h6 : (L : ℝ) * (2 * η') ≤ η := by
    rw [hη']; field_simp; linarith
  linarith

end

end SchattenPDeepLinearCriticalExponents
