/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SchattenPDeepLinearCriticalExponents.Minor
public import SchattenPDeepLinearCriticalExponents.Lemma9
public import SchattenPDeepLinearCriticalExponents.GoodSolution

/-!
# Uniqueness along solutions with integrable minors

Gronwall's inequality with an integrable rate for differences of curves; the uniqueness of the early
flow, for `1 < p < ∞`, on an interval on which one solution has nonzero gradients and compressed
determinants with a finite integral of a suitable negative power; and the divergence of the integral
of `|F| ^ (-1/2)` at a double zero of `F`. In the written proof Lemma 5 plays this part.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

/-- `curve_zero` with a rate that is only integrable. -/
theorem curve_zero_of_integrable {X : ℝ → Layers h} (hX : ∀ l i j, IsAC fun t => X t l i j) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) {k : ℝ → ℝ} (hk : IntervalIntegrable k volume a b) (hk0 : ∀ t, 0 ≤ k t) (h0 : X a = 0)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo a b → ∃ X' : Layers h, (∀ l i j, HasDerivAt (fun s => X s l i j) (X' l i j) t) ∧
      ∀ l, nF (lay X' l) ≤ k t * ‖X t‖) : ∀ t ∈ Icc a b, X t = 0 := by
  set f : ℝ → ℝ := fun t => ∑ l, ∑ i, ∑ j, X t l i j * X t l i j with hf
  have hfl : ∀ t, f t = ∑ l, frob (lay (X t) l) (lay (X t) l) := fun t => by
    simp only [hf, frob_eq_sum]; rfl
  have hS : ∀ t, 0 ≤ f t := fun t => by rw [hfl]; exact Finset.sum_nonneg fun l _ => frob_self_nonneg _
  have hl : ∀ t l, nF (lay (X t) l) ≤ √(f t) := fun t l => by
    refine Real.sqrt_le_sqrt ?_
    rw [hfl]
    exact Finset.single_le_sum (f := fun l => frob (lay (X t) l) (lay (X t) l)) (fun l _ => frob_self_nonneg _)
      (Finset.mem_univ l)
  have hle : ∀ t, ‖X t‖ ≤ √(f t) := by
    intro t
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      fun i => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    exact (abs_entry_le_nF (lay (X t) l) i j).trans (hl t l)
  have hAC : IsAC f := IsAC.sum _ fun l _ => IsAC.sum _ fun i _ => IsAC.sum _ fun j _ => (hX l i j).mul (hX l i j)
  have h1 := ac_gronwall (k := fun t => 2 * L * k t) hab (hAC.on ha hab) (hk.const_mul _) (by
    filter_upwards [hd] with t ht htab
    obtain ⟨X', d1, d2⟩ := ht htab
    refine ⟨_, HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (d1 l i j).mul (d1 l i j), ?_⟩
    have h2 : ∀ l, frob (lay X' l) (lay (X t) l) ≤ k t * f t := fun l => by
      calc _ ≤ nF (lay X' l) * nF (lay (X t) l) := frob_le_nF _ _
        _ ≤ (k t * √(f t)) * √(f t) := mul_le_mul ((d2 l).trans (mul_le_mul_of_nonneg_left (hle t) (hk0 t))) (hl t l)
            (nF_nonneg _) (mul_nonneg (hk0 t) (Real.sqrt_nonneg _))
        _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (hS t)]
    calc ∑ l, ∑ i, ∑ j, (X' l i j * X t l i j + X t l i j * X' l i j)
        = ∑ l, 2 * frob (lay X' l) (lay (X t) l) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [frob_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change X' l i j * X t l i j + X t l i j * X' l i j = 2 * (X' l i j * X t l i j)
          ring
      _ ≤ ∑ _l : Fin L, 2 * (k t * f t) := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h2 l) two_pos.le
      _ = 2 * L * k t * f t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring) (by
    rw [hf]; simp [h0])
  intro t ht
  have h2 := h1 t ht
  have h3 := hle t
  rw [Real.sqrt_eq_zero_of_nonpos h2] at h3
  exact norm_le_zero_iff.1 h3

theorem early_grad_lipschitz (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ W W' : Layers h, ‖W‖ ≤ R → ‖W'‖ ≤ R → ∀ l,
      nF (grad M W l - grad M W' l) ≤ K * ‖W - W'‖ := by
  have h1 : ContDiff ℝ 1 fun W : Layers h => (fun l i j => grad M W l i j : Layers h) := by
    refine contDiff_pi.2 fun l => contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [grad, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun k _ => (ContDiff.sum fun k' _ => (contDiff_suf _ _ _).mul
      contDiff_const).mul (contDiff_pre _ _ _)
  obtain ⟨K, h2⟩ := h1.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall (0 : Layers h) R)
    (isCompact_closedBall _ _)
  refine ⟨layF h * K, mul_nonneg (layF_nonneg h) K.2, fun W W' hW hW' l => ?_⟩
  have h4 := h2.dist_le_mul W (by simpa using hW) W' (by simpa using hW')
  rw [dist_eq_norm, dist_eq_norm] at h4
  have h5 := nF_lay_le ((fun l i j => grad M W l i j : Layers h) - (fun l i j => grad M W' l i j)) l
  refine h5.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (layF_nonneg h)

theorem early_velocity {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : Layers h}
    {X : Layers h} {l : Fin L} (hX : IsSteepest p (res M 0 W) W l (X l)) (hG : grad M W l ≠ 0) :
    lay X l = sdir p (grad M W l) := by
  rw [res_zero] at hX
  obtain ⟨h1, h2⟩ := (isSteepest_iff_dnorm (coe_gt hp) _ _ l _).1 hX
  exact eq_sdir (coe_gt hp) ENNReal.coe_ne_top hG h1 h2

theorem ofReal_rpow_le_npow {β : ℝ} (hβ : 0 < β) (x : ℝ) : ENNReal.ofReal (|x| ^ (-β)) ≤ npow β x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [npow_zero hβ]; exact le_top
  · rw [npow_eq β hx]

theorem intervalIntegrable_of_npow {β : ℝ} (hβ : 0 < β) {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hint : ∫⁻ t in Icc a b, npow β (F t) ≠ ∞) :
    IntervalIntegrable (fun t => |F t| ^ (-β)) volume a b ∧ ∀ᵐ t : ℝ, t ∈ Ioo a b → F t ≠ 0 := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine ⟨?_, ?_⟩
    · exact ((continuous_abs.comp_continuousOn hF).aemeasurable measurableSet_Icc |>.pow_const _).aestronglyMeasurable
    · refine lt_of_le_of_lt (lintegral_mono fun t => ?_) (lt_top_iff_ne_top.2 hint)
      rw [Real.enorm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact ofReal_rpow_le_npow hβ _
  · have h1 : AEMeasurable (fun t => npow β (F t)) (volume.restrict (Icc a b)) :=
      ((continuous_npow β).comp_continuousOn hF).aemeasurable measurableSet_Icc
    have h2 := ae_lt_top' h1 hint
    rw [ae_restrict_iff' measurableSet_Icc] at h2
    filter_upwards [h2] with t ht htab h0
    have h3 := ht (Ioo_subset_Icc_self htab)
    rw [h0, npow_zero hβ] at h3
    exact lt_irrefl _ h3

/-- **Uniqueness of the early flow.** It replaces the uniqueness statement (4.3) of the written proof. -/
theorem unique_of_integrable {p : ℝ≥0} (hp : 1 < p) (hr : 0 < r) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsAlignedFrame U V Q)
    {β : ℝ} (hβ : 0 < β) (hβe : 1 - 1 / ((p : ℝ) - 1) ≤ β) {Y W : ℝ → Layers h} (hY : GFlow p M 0 Y)
    (hW : GFlow p M 0 W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h0 : W a = Y a)
    (hne : ∀ t ∈ Icc a b, ∀ l, grad M (Y t) l ≠ 0)
    (hint : ∀ l, ∫⁻ t in Icc a b, npow β (minor Q (Y t) l) ≠ ∞) : ∀ t ∈ Icc a b, W t = Y t := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hsub : Icc a b ⊆ Ici 0 := fun t ht => ha.trans ht.1
  have hYc : ContinuousOn Y (Icc a b) := ((hY.speed hp1).continuousOn hp0).mono hsub
  have hWc : ContinuousOn W (Icc a b) := ((hW.speed hp1).continuousOn hp0).mono hsub
  obtain ⟨R1, hR1⟩ := (isCompact_Icc.image_of_continuousOn hYc).isBounded.exists_norm_le
  obtain ⟨R2, hR2⟩ := (isCompact_Icc.image_of_continuousOn hWc).isBounded.exists_norm_le
  set R := max R1 R2 with hR
  have hYR : ∀ t ∈ Icc a b, ‖Y t‖ ≤ R := fun t ht => (hR1 _ (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hWR : ∀ t ∈ Icc a b, ‖W t‖ ≤ R := fun t ht => (hR2 _ (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  obtain ⟨K1, hK1, hlip⟩ := early_grad_lipschitz M R
  have hGc : ∀ l, ContinuousOn (fun t => nF (grad M (Y t) l)) (Icc a b) := fun l => by
    have h1 : Continuous fun W : Layers h => grad M W l := by
      have h2 := (continuous_grad (h := h) l).comp (Continuous.prodMk_right M)
      exact h2
    have h3 : Continuous fun W : Layers h => nF (grad M W l) := Real.continuous_sqrt.comp (h1.frob h1)
    exact h3.comp_continuousOn hYc
  have hbd : ∀ l, ∃ c > (0 : ℝ), ∃ R' > (0 : ℝ), ∀ t ∈ Icc a b, c ≤ nF (grad M (Y t) l) ∧ nF (grad M (Y t) l) ≤ R' := by
    intro l
    obtain ⟨t1, ht1, h1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) (hGc l)
    obtain ⟨t2, ht2, h2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) (hGc l)
    have h3 : 0 < nF (grad M (Y t1) l) := lt_of_le_of_ne (nF_nonneg _) fun h => hne t1 ht1 l (nF_eq_zero.1 h.symm)
    exact ⟨_, h3, _, h3.trans_le (h2 ht1), fun t ht => ⟨h1 ht, h2 ht⟩⟩
  choose c hc R' hR' hcR using hbd
  choose K2 hK2 hsens using fun l => sdir_sens (m := h (Fin.succ l)) (n := h (Fin.castSucc l)) hp hβ hβe (hc l) (R' l)
  choose C hC hmin using fun l => minor_le_sval (h := h) hr hM hQ (hR' l)
  set k : ℝ → ℝ := fun t => ∑ l, K2 l * C l ^ β * K1 * |minor Q (Y t) l| ^ (-β) with hk
  have hk1 : ∀ t l, 0 ≤ K2 l * C l ^ β * K1 * |minor Q (Y t) l| ^ (-β) := fun t l => by
    have := hK2 l; have := hC l; positivity
  have hI := fun l => intervalIntegrable_of_npow hβ hab ((continuous_minor Q l).comp_continuousOn hYc) (hint l)
  have hkI : IntervalIntegrable k volume a b := by
    have h1 := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) Finset.univ
      (f := fun l t => K2 l * C l ^ β * K1 * |minor Q (Y t) l| ^ (-β)) fun l _ => (hI l).1.const_mul _
    have h2 : k = ∑ l, fun t => K2 l * C l ^ β * K1 * |minor Q (Y t) l| ^ (-β) := by
      funext t; rw [Finset.sum_apply]
    rw [h2]; exact h1
  have hzero := curve_zero_of_integrable (X := fun t => Y t - W t) (a := a) (b := b) (k := k)
    (fun l i j => by
      have := (hY.1.entry l i j).add (hW.1.entry l i j).neg
      simpa only [Pi.sub_apply, sub_eq_add_neg] using this) ha hab
    hkI (fun t => Finset.sum_nonneg fun l _ => hk1 t l)
    (by simp only [h0]; exact sub_self _) (by
      filter_upwards [ae_Ioo_of_ae hY.1.ae_hasDerivAt ha (b := b), ae_Ioo_of_ae hY.2 ha (b := b),
        ae_Ioo_of_ae hW.1.ae_hasDerivAt ha (b := b), ae_Ioo_of_ae hW.2 ha (b := b), ae_all_iff.2 fun l => (hI l).2]
        with t d1 d2 d3 d4 d5 ht
      have htI := Ioo_subset_Icc_self ht
      refine ⟨velocity Y t - velocity W t, fun l i j => (d1 ht l i j).sub (d3 ht l i j), fun l => ?_⟩
      have hm := hmin l (Y t) l (hcR l t htI).2
      have hm0 : 0 < |minor Q (Y t) l| := abs_pos.2 (d5 l ht)
      have hσ : 0 < sval (grad M (Y t) l) (r - 1) := pos_of_mul_pos_right (hm0.trans_le hm) (hC l).le
      have hrk := svdK_grad_eq hr hM hσ
      have e1 : lay (velocity Y t) l = sdir p (grad M (Y t) l) := early_velocity hp (d2 ht l) (hne t htI l)
      have h1 := hsens l (grad M (Y t) l) (grad M (W t) l) (lay (velocity W t) l) _ hσ (hcR l t htI).1 (hcR l t htI).2
        (by rw [hrk]; exact svdK_grad_le hM _ _) (fun i hi => sval_antitone _ (by omega)) (d4 ht l).1
        fun hG => early_velocity hp (d4 ht l) hG
      have h2 := hlip (Y t) (W t) (hYR t htI) (hWR t htI) l
      have h3 : sval (grad M (Y t) l) (r - 1) ^ (-β) ≤ C l ^ β * |minor Q (Y t) l| ^ (-β) := by
        have q1 : |minor Q (Y t) l| / C l ≤ sval (grad M (Y t) l) (r - 1) := by
          rw [div_le_iff₀ (hC l), mul_comm]; exact hm
        refine (Real.rpow_le_rpow_of_nonpos (div_pos hm0 (hC l)) q1 (by linarith)).trans (le_of_eq ?_)
        rw [Real.div_rpow hm0.le (hC l).le, Real.rpow_neg (hC l).le]
        field_simp
      change nF (lay (velocity Y t) l - lay (velocity W t) l) ≤ k t * ‖Y t - W t‖
      rw [e1]
      calc _ ≤ _ := h1
        _ ≤ K2 l * (C l ^ β * |minor Q (Y t) l| ^ (-β)) * (K1 * ‖Y t - W t‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 (hK2 l)) h2 (nF_nonneg _)
              (mul_nonneg (hK2 l) (mul_nonneg (Real.rpow_nonneg (hC l).le _) (Real.rpow_nonneg (abs_nonneg _) _)))
        _ = K2 l * C l ^ β * K1 * |minor Q (Y t) l| ^ (-β) * ‖Y t - W t‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun l => K2 l * C l ^ β * K1 * |minor Q (Y t) l| ^ (-β)) (fun l _ => hk1 t l) (Finset.mem_univ l))
            (norm_nonneg _))
  exact fun t ht => (sub_eq_zero.1 (hzero t ht)).symm

/-- This excludes, for almost every start, a time at which `⟨M, P⟩` and all gradients vanish. -/
theorem lintegral_half_top {F : ℝ → ℝ} {a t₀ C : ℝ} (hat : a < t₀) (hC : 0 < C)
    (hF : ∀ t ∈ Icc a t₀, |F t| ≤ C * (t₀ - t) ^ 2) : ∫⁻ t in Icc a t₀, npow (1 / 2) (F t) = ∞ := by
  by_contra hfin
  have h1 : ∀ t ∈ Ioo a t₀, ENNReal.ofReal ((√C)⁻¹ * (t₀ - t)⁻¹) ≤ npow (1 / 2) (F t) := by
    intro t ht
    have ht0 : 0 < t₀ - t := sub_pos.2 ht.2
    rcases eq_or_ne (F t) 0 with h0 | h0
    · rw [h0, npow_zero (by norm_num)]; exact le_top
    · rw [npow_eq _ h0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := hF t (Ioo_subset_Icc_self ht)
      calc (√C)⁻¹ * (t₀ - t)⁻¹ = (C * (t₀ - t) ^ 2) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hC.le, Real.sqrt_sq ht0.le, mul_inv]
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (abs_pos.2 h0) h2 (by norm_num)
  have h3 : IntegrableOn (fun t => (√C)⁻¹ * (t₀ - t)⁻¹) (Ioo a t₀) := by
    refine ⟨((measurable_const.sub measurable_id).inv.const_mul _).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hfin)
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) (lintegral_mono_set Ioo_subset_Icc_self)
    rw [Real.enorm_of_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (sub_pos.2 ht.2).le))]
    exact h1 t ht
  have h4 : IntervalIntegrable (fun t => (t - t₀)⁻¹) volume a t₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le]
    refine (h3.const_mul (-√C)).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
    have : t₀ - t ≠ 0 := (sub_pos.2 ht.2).ne'
    have h5 : t - t₀ ≠ 0 := (sub_neg.2 ht.2).ne
    have h6 : √C ≠ 0 := (Real.sqrt_pos.2 hC).ne'
    change -√C * ((√C)⁻¹ * (t₀ - t)⁻¹) = (t - t₀)⁻¹
    rw [← neg_sub t t₀, inv_neg]; field_simp
  rw [intervalIntegrable_sub_inv_iff] at h4
  rcases h4 with h4 | h4
  · exact hat.ne h4
  · exact h4 right_mem_uIcc

end SchattenPDeepLinearCriticalExponents
