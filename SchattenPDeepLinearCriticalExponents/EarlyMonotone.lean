/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.EarlyNegative

/-!
# Monotone alignment and the limits of the early flow

Lemma 3 of the written proof, for `L ≥ 2` and `1 < p < ∞`. Once `⟨M, P⟩` is positive along a
solution of the early flow, it stays positive, the alignment `J_p` is nondecreasing, and `W(t) / t`
approaches the compact set `K`. The limits are found by rescaling a solution at large times.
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

theorem align_eq (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) (t : ℝ) :
    align p M (W t) = frob M (net (W t)) / growthBound p W t t := by
  rw [align, growthBound]; simp

theorem prod_schatten_pos {p : ℝ≥0∞} (hp : p ≠ 0) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : Layers h} (hf : frob M (net W) ≠ 0) : 0 < ∏ l, schatten p (lay W l) :=
  Finset.prod_pos fun l _ => schatten_pos hp (grad_ne_zero_lay hf l).2

theorem Speed.prod_le_growthBound {p : ℝ≥0∞} (hp : 1 < p) {W : ℝ → Layers h} (hW : Speed p W) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : ∏ l, schatten p (lay (W b) l) ≤ growthBound p W a b :=
  Finset.prod_le_prod₀ (fun _ _ => schatten_nonneg _ _) fun l _ => hW.schatten_le hp ha hab l

/-- The integrated form of (3.1) of the written proof. -/
theorem GFlow.ratio_le {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : 0 < frob M (net (W a))) :
    align p M (W a) * growthBound p W a b ≤ frob M (net (W b)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hne : ∀ l, W a l ≠ 0 := fun l h0 => (grad_ne_zero_lay hf.ne' l).2 h0
  have hS := hW.speed hp
  have hρ : ∀ t, a ≤ t → 0 < growthBound p W a t := fun t ht => growthBound_pos hp0 hne ht
  have hτ : ∀ t, a ≤ t → ∀ l, 0 < t - a + schatten p (lay (W a) l) := fun t ht l => by
    have : 0 < schatten p (lay (W a) l) := schatten_pos hp0 fun h0 => hne l h0
    linarith
  rw [align_eq, ← le_div_iff₀ (hρ b hab)]
  refine ac_mono (f := fun t => frob M (net (W t)) / growthBound p W a t) hab ?_ ?_
  · have h1 : AbsolutelyContinuousOnInterval (fun t => frob M (net (W t))) a b := by
      have := (isAC_pot M 0 hW.1).on ha hab
      simpa only [pot_zero] using this
    have h2 : AbsolutelyContinuousOnInterval (fun t => (growthBound p W a t)⁻¹) a b := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (contDiff_growthBound p W a).contDiffWithinAt.inv (hρ t ht.1).ne'
    exact h1.fun_mul h2
  · filter_upwards [ae_Ioo_of_ae (hW.ae_hasDerivAt_pot hp) ha (b := b)] with t ht htab
    have hta := htab.1.le
    have h1 := ht htab
    simp only [pot_zero] at h1
    have h2 := hasDerivAt_growthBound (p := p) (W := W) (t₀ := a) (t := t) fun l => (hτ t hta l).ne'
    refine ⟨_, h1.div h2 (hρ t hta).ne', div_nonneg ?_ (sq_nonneg _)⟩
    have h3 : frob M (net (W t)) * ∑ l, (t - a + schatten p (lay (W a) l))⁻¹ ≤ rate p M 0 (W t) := by
      rw [Finset.mul_sum, rate_zero]
      exact Finset.sum_le_sum fun l _ => le_dnorm_grad hp _ _ l (hτ t hta l) (hS.schatten_le hp ha hta l)
    have h4 := mul_le_mul_of_nonneg_right h3 (hρ t hta).le
    linarith

theorem GFlow.frob_pos {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : 0 < frob M (net (W a))) : 0 < frob M (net (W b)) := by
  have := hW.mono_pot hp ha hab
  rw [pot_zero, pot_zero] at this
  linarith

theorem GFlow.align_le {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : 0 < frob M (net (W a))) : align p M (W a) ≤ align p M (W b) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h1 := prod_schatten_pos hp0 (hW.frob_pos hp ha hab hf).ne'
  have h2 := hW.ratio_le hp ha hab hf
  have h3 : 0 ≤ align p M (W a) :=
    div_nonneg hf.le (Finset.prod_nonneg fun _ _ => schatten_nonneg _ _)
  rw [align, align, le_div_iff₀ h1]
  exact (mul_le_mul_of_nonneg_left ((hW.speed hp).prod_le_growthBound hp ha hab) h3).trans h2

theorem top_div_nat (L : ℕ) : (∞ : ℝ≥0∞) / (L : ℝ≥0∞) = ∞ := ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top L)

theorem frob_net_le (hL : 0 < L) {p : ℝ≥0∞} (hp : p ≠ 0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) : frob M (net W) ≤ dnorm ∞ M * ∏ l, schatten p (lay W l) := by
  refine (frob_le_mul (by simp) M (net W)).trans (mul_le_mul_of_nonneg_left ?_ (dnorm_nonneg _ _))
  have h1 := schatten_net_le hL (p := ∞) (by simp) W
  rw [top_div_nat] at h1
  refine h1.trans (Finset.prod_le_prod₀ (fun _ _ => schatten_nonneg _ _) fun l _ => ?_)
  rw [schatten_top]
  exact sval_le_schatten hp _ 0

theorem align_le_bound (hL : 0 < L) {p : ℝ≥0∞} (hp : p ≠ 0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) : align p M W ≤ dnorm ∞ M := by
  rcases (Finset.prod_nonneg fun l (_ : l ∈ Finset.univ) => schatten_nonneg p (lay W l)).eq_or_lt with h0 | h0
  · rw [align]
    change _ / ∏ l, schatten p (lay W l) ≤ _
    rw [← h0, div_zero]; exact dnorm_nonneg _ _
  · exact (div_le_iff₀ h0).2 (frob_net_le hL hp M W)

/-- A form of the definition of `K` that is closed under limits. -/
theorem mem_criticalSet_iff (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {V : Layers h} :
    V ∈ criticalSet p M ↔ 0 < frob M (net V) ∧ ∀ l, schatten p (lay V l) ≤ 1 ∧
      dnorm p (grad M V l) ≤ frob M (net V) := by
  constructor
  · intro hV
    have h1 : ∀ l, schatten p (lay V l) ≤ 1 ∧ dnorm p (grad M V l) ≤ frob M (net V) := fun l => by
      have := (isSteepest_iff_dnorm hp M V l (V l)).1 (hV l).2
      rwa [← frob_grad_lay M V l]
    refine ⟨?_, h1⟩
    obtain ⟨X, hX⟩ := (hV ⟨0, hL⟩).1
    refine lt_of_lt_of_le (dnorm_pos hp ?_) (h1 ⟨0, hL⟩).2
    intro h0
    rw [layerPairing_eq, h0, frob_zero_left] at hX
    exact hX rfl
  · rintro ⟨h1, h2⟩ l
    refine ⟨⟨V l, ?_⟩, (isSteepest_iff_dnorm hp M V l (V l)).2 ⟨(h2 l).1, ?_⟩⟩
    · rw [layerPairing_eq]
      exact (frob_grad_lay M V l).trans_ne h1.ne'
    · exact (h2 l).2.trans (frob_grad_lay M V l).ge

theorem criticalSet_schatten (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {V : Layers h} (hV : V ∈ criticalSet p M) (l : Fin L) :
    schatten p (lay V l) = 1 := by
  obtain ⟨h1, h2⟩ := (mem_criticalSet_iff hL hp).1 hV
  refine le_antisymm (h2 l).1 ?_
  have h3 := frob_le_mul hp (grad M V l) (lay V l)
  rw [frob_grad_lay] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_right (h2 l).2 (schatten_nonneg _ _))
  exact (le_mul_iff_one_le_right h1).1 h4

theorem criticalSet_align (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {V : Layers h} (hV : V ∈ criticalSet p M) :
    align p M V = frob M (net V) := by
  have : ∏ l, schatten p (Matrix.of (V l)) = 1 := Finset.prod_eq_one fun l _ => criticalSet_schatten hL hp hV l
  rw [align, this, div_one]

theorem isCompactSVD_svd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsCompactSVD M (svdU M) (fun i : Fin (svdK M) => sval M i) (svdV M) :=
  ⟨svdU_orth M, svdV_orth M, fun _ _ hij => sval_antitone M hij, fun i => svdK_pos M i.2, (svd_eq M).symm⟩

theorem svdK_pos_of_ne {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) : 0 < svdK M := by
  by_contra h0
  exact hM (eq_zero_of_sval (svdK_zero M (by omega)))

theorem isCompact_of_bdd {S : Set (Layers h)} (hS : IsClosed S) {R : ℝ} (hR : ∀ x ∈ S, ‖x‖ ≤ R) : IsCompact S :=
  Metric.isCompact_of_isClosed_isBounded hS ((isBounded_iff_forall_norm_le).2 ⟨R, hR⟩)

theorem continuous_f (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    Continuous fun W : Layers h => frob M (net W) := continuous_const.frob continuous_net

theorem continuous_schatten_lay {p : ℝ≥0∞} (hp : p ≠ 0) (l : Fin L) :
    Continuous fun W : Layers h => schatten p (lay W l) := (continuous_schatten hp).comp (continuous_lay l)

theorem continuous_dnorm_grad {p : ℝ≥0∞} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (l : Fin L) : Continuous fun W : Layers h => dnorm p (grad M W l) := by
  have h1 := (continuous_grad (h := h) l).comp (continuous_const.prodMk continuous_id : Continuous fun W => (M, W))
  exact (continuous_dnorm hp).comp h1

theorem continuousAt_align {p : ℝ≥0∞} (hp : p ≠ 0) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {V : Layers h} (hV : frob M (net V) ≠ 0) : ContinuousAt (align p M) V := by
  have h1 : Continuous fun W : Layers h => ∏ l, schatten p (lay W l) :=
    continuous_finsetProd _ fun l _ => continuous_schatten_lay hp l
  exact (continuous_f M).continuousAt.div h1.continuousAt (prod_schatten_pos hp hV).ne'

theorem isCompact_criticalSet (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 < p)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) : IsCompact (criticalSet (h := h) p M) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  by_cases hM : M = 0
  · have : criticalSet (h := h) p M = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro V hV
      have := ((mem_criticalSet_iff hL hp).1 hV).1
      rw [hM, frob_zero_left] at this
      exact lt_irrefl _ this
    rw [this]; exact isCompact_empty
  have hr := svdK_pos_of_ne hM
  set σ := sval M (svdK M - 1)
  have hσ : 0 < σ := svdK_pos M (by omega)
  have hR : (0 : ℝ) < (svdK M : ℝ) ^ (L - 1) := by
    have : (0 : ℝ) < svdK M := by exact_mod_cast hr
    positivity
  have e : criticalSet (h := h) p M = {V | σ / (svdK M : ℝ) ^ (L - 1) ≤ frob M (net V)} ∩
      ⋂ l, ({V | schatten p (lay V l) ≤ 1} ∩ {V | dnorm p (grad M V l) ≤ frob M (net V)}) := by
    ext V
    rw [mem_criticalSet_iff hL hp]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine and_congr_left fun h2 => ⟨fun h1 => ?_, fun h1 => lt_of_lt_of_le (div_pos hσ hR) h1⟩
    have h3 := gradient_inequality hL hr (isCompactSVD_svd M) V
    change σ * _ ≤ _ at h3
    rw [abs_of_pos h1] at h3
    have h4 : ∏ l, sval (grad M V l) 0 ≤ frob M (net V) ^ L := by
      calc _ ≤ ∏ _l : Fin L, frob M (net V) := Finset.prod_le_prod₀ (fun _ _ => sval_nonneg _ _) fun l _ =>
            (sval_le_dnorm hp _ 0).trans (h2 l).2
        _ = _ := by simp
    have h5 : frob M (net V) ^ L = frob M (net V) ^ (L - 1) * frob M (net V) := by
      rw [← pow_succ]; congr 1; omega
    rw [h5] at h4
    rw [div_le_iff₀ hR]
    have h6 := h3.trans (mul_le_mul_of_nonneg_left h4 hR.le)
    have h7 : 0 < frob M (net V) ^ (L - 1) := pow_pos h1 _
    refine le_of_mul_le_mul_right ?_ h7
    linarith
  have hcl : IsClosed (criticalSet (h := h) p M) := by
    rw [e]
    exact (isClosed_le continuous_const (continuous_f M)).inter (isClosed_iInter fun l =>
      (isClosed_le (continuous_schatten_lay hp0 l) continuous_const).inter
        (isClosed_le (continuous_dnorm_grad hp M l) (continuous_f M)))
  refine isCompact_of_bdd hcl (R := layBound h * 1) fun V hV => ?_
  exact norm_le_of_schatten hp0 zero_le_one fun l => (criticalSet_schatten hL hp hV l).le

/-- The equality discussion for (3.1). It replaces the study of complete solutions in the limit set. -/
theorem critical_of_const (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {Y : ℝ → Layers h} (hY : GFlow p M 0 Y) (hY0 : Y 0 = 0) {j : ℝ}
    (hf : ∀ u, 0 < u → 0 < frob M (net (Y u))) (hj : ∀ u, 0 < u → align p M (Y u) = j) :
    Y 1 ∈ criticalSet p M ∧ align p M (Y 1) = j := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hS := hY.speed hp
  have hjpos : 0 < j := by
    rw [← hj 1 one_pos]
    exact div_pos (hf 1 one_pos) (prod_schatten_pos hp0 (hf 1 one_pos).ne')
  have h1 : ∀ a b, 0 < a → a ≤ b → ∀ l, schatten p (lay (Y b) l) = b - a + schatten p (lay (Y a) l) := by
    intro a b ha hab l
    have hb := ha.trans_le hab
    have h2 := hY.ratio_le hp ha.le hab (hf a ha)
    have h3 := prod_schatten_pos hp0 (hf b hb).ne'
    have h4 : frob M (net (Y b)) = j * ∏ l, schatten p (lay (Y b) l) := by
      rw [← hj b hb, align]; exact (div_mul_cancel₀ _ h3.ne').symm
    rw [hj a ha, h4] at h2
    have h5 := le_of_mul_le_mul_left h2 hjpos
    refine le_antisymm (hS.schatten_le hp ha.le hab l) ?_
    by_contra hlt
    push Not at hlt
    refine absurd h5 (not_le.2 ?_)
    refine Finset.prod_lt_prod₀ (fun i _ => schatten_pos hp0 (grad_ne_zero_lay (hf b hb).ne' i).2)
      (fun i _ => hS.schatten_le hp ha.le hab i) ⟨l, Finset.mem_univ l, hlt⟩
  have h2 : ∀ b, 0 < b → ∀ l, schatten p (lay (Y b) l) = b := by
    intro b hb l
    have hc : Tendsto (fun a => b - a + schatten p (lay (Y a) l)) (𝓝[>] 0) (𝓝 (b - 0 + schatten p (lay (Y 0) l))) := by
      have h3 : Tendsto Y (𝓝[>] 0) (𝓝 (Y 0)) :=
        ((hS.continuousOn hp0) 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      exact (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).add
        (((continuous_schatten_lay hp0 l).tendsto _).comp h3)
    have h4 : Tendsto (fun a => b - a + schatten p (lay (Y a) l)) (𝓝[>] 0) (𝓝 (schatten p (lay (Y b) l))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb] with a ha
      exact h1 a b ha.1 ha.2.le l
    rw [tendsto_nhds_unique h4 hc, hY0]
    have : lay (0 : Layers h) l = 0 := rfl
    rw [this, schatten_zero hp0]; ring
  have h3 : ∀ b, 0 < b → frob M (net (Y b)) = j * b ^ L := by
    intro b hb
    have h4 := prod_schatten_pos hp0 (hf b hb).ne'
    have h5 : ∏ l, schatten p (lay (Y b) l) = b ^ L := by simp [h2 b hb]
    rw [← h5, ← hj b hb, align]; exact (div_mul_cancel₀ _ h4.ne').symm
  have hge : ∀ u, 0 < u → ∀ l, j * u ^ (L - 1) ≤ dnorm p (grad M (Y u) l) := by
    intro u hu l
    have := le_dnorm_grad hp M (Y u) l hu (h2 u hu l).le
    rw [h3 u hu] at this
    refine le_trans (le_of_eq ?_) this
    rw [eq_div_iff hu.ne', mul_assoc, ← pow_succ]
    congr 2; omega
  have hrate : rate p M 0 (Y 1) ≤ L * j := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hcont := (hS.continuousOn_rate hp M 0) 1 zero_le_one
    have h4 : ∀ᶠ u in 𝓝[≥] (1 : ℝ), c < rate p M 0 (Y u) := by
      have := hcont.mono (Set.Ici_subset_Ici.2 zero_le_one)
      exact this.eventually (lt_mem_nhds hc2)
    have h5 : HasDerivWithinAt (fun u : ℝ => j * u ^ L) (j * (L * 1 ^ (L - 1))) (Ioi 1) 1 :=
      ((hasDerivAt_pow L 1).const_mul j).hasDerivWithinAt
    have h6 : ∀ᶠ u in 𝓝[>] (1 : ℝ), (j * u ^ L - j) / (u - 1) < c := by
      have := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h5
      have h7 := this.eventually (gt_mem_nhds (show j * (L * 1 ^ (L - 1)) < c by simpa [mul_comm] using hc1))
      filter_upwards [h7] with u hu
      rwa [slope_def_field, one_pow, mul_one] at hu
    obtain ⟨ε, hε, h7⟩ := (mem_nhdsGE_iff_exists_Icc_subset.1 h4)
    obtain ⟨u, hu1, hu2⟩ := (h6.and (Ioc_mem_nhdsGT (show (1 : ℝ) < ε from hε))).exists
    have h8 := hY.pot_sub hp zero_le_one hu2.1.le
    rw [pot_zero, pot_zero, h3 u (by linarith [hu2.1]), h3 1 one_pos, one_pow, mul_one] at h8
    have h9 : c * (u - 1) ≤ ∫ s in (1 : ℝ)..u, rate p M 0 (Y s) := by
      have := intervalIntegral.integral_mono_on (μ := volume) hu2.1.le (f := fun _ => c)
        (g := fun s => rate p M 0 (Y s)) intervalIntegrable_const
        (hS.intervalIntegrable_rate hp M 0 zero_le_one (by linarith [hu2.1])) fun s hs =>
          (h7 ⟨hs.1, hs.2.trans hu2.2⟩ : c < _).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    rw [h8] at h9
    rw [div_lt_iff₀ (by linarith [hu2.1])] at hu1
    linarith
  refine ⟨(mem_criticalSet_iff hL hp).2 ⟨hf 1 one_pos, fun l => ⟨(h2 1 one_pos l).le, ?_⟩⟩, hj 1 one_pos⟩
  have h4 : ∀ l, j ≤ dnorm p (grad M (Y 1) l) := fun l => by simpa using hge 1 one_pos l
  rw [h3 1 one_pos, one_pow, mul_one]
  rw [rate_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hrate
  have h5 : ((L : ℝ) - 1) * j ≤ ∑ i ∈ Finset.univ.erase l, dnorm p (grad M (Y 1) i) := by
    have := Finset.card_nsmul_le_sum (Finset.univ.erase l) (fun i => dnorm p (grad M (Y 1) i)) j fun i _ => h4 i
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hL, Nat.cast_one] at this
    exact this
  linarith

theorem GFlow.exists_align_limit (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hf : 0 < frob M (net (W t₁))) :
    ∃ j, Tendsto (fun t => align p M (W t)) atTop (𝓝 j) ∧ align p M (W t₁) ≤ j := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hm : Monotone fun t => align p M (W (max t t₁)) := fun a b hab =>
    hW.align_le hp (ht₁.trans (le_max_right _ _)) (max_le_max_right _ hab)
      (hW.frob_pos hp ht₁ (le_max_right _ _) hf)
  have hb : BddAbove (range fun t => align p M (W (max t t₁))) := ⟨dnorm ∞ M, by
    rintro _ ⟨t, rfl⟩; exact align_le_bound hL hp0 M _⟩
  have h1 := tendsto_atTop_ciSup hm hb
  refine ⟨_, h1.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop t₁] with t ht
    rw [max_eq_left ht]
  · have := le_ciSup hb t₁
    simpa only [max_self] using this

/-- The rescaling of a solution at large times in Lemma 3. -/
theorem GFlow.direction_limit (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hf : 0 < frob M (net (W t₁))) {j : ℝ}
    (hj : Tendsto (fun t => align p M (W t)) atTop (𝓝 j)) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ∃ (φ : ℕ → ℕ) (V : Layers h), StrictMono φ ∧ V ∈ criticalSet p M ∧ align p M V = j ∧
      Tendsto (fun n => (τ (φ n))⁻¹ • W (τ (φ n))) atTop (𝓝 V) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set τ' : ℕ → ℝ := fun n => max (τ n) 1
  have hτ'0 : ∀ n, 0 < τ' n := fun n => zero_lt_one.trans_le (le_max_right _ _)
  have hτ' : Tendsto τ' atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hτ
  have hz : ∀ n, GFlow p M 0 fun u => (τ' n)⁻¹ • W (τ' n * u) := fun n => by
    simpa only [zero_mul] using hW.rescale hL hp (hτ'0 n)
  have hinv : Tendsto (fun n => (τ' n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hτ'
  obtain ⟨φ, Y, hφ, hY, hY0, hlim⟩ := exists_limit_gflow hp M (c := fun _ => 0) tendsto_const_nhds hz (w := 0) (by
    simp only [mul_zero]
    simpa using hinv.smul_const (W 0))
  have hpt : ∀ u, 0 ≤ u → Tendsto (fun n => (τ' (φ n))⁻¹ • W (τ' (φ n) * u)) atTop (𝓝 (Y u)) := fun u hu =>
    (hlim u).tendsto_at ⟨hu, le_rfl⟩
  have hφ' := hφ.tendsto_atTop
  set J := align p M (W t₁)
  have hJ : 0 < J := div_pos hf (prod_schatten_pos hp0 hf.ne')
  have hYf : ∀ u, 0 < u → J * u ^ L ≤ frob M (net (Y u)) := by
    intro u hu
    have h1 : Tendsto (fun n => J * (u - (τ' (φ n))⁻¹ * t₁) ^ L) atTop (𝓝 (J * (u - 0 * t₁) ^ L)) :=
      ((tendsto_const_nhds.sub ((hinv.comp hφ').mul_const _)).pow L).const_mul J
    rw [zero_mul, sub_zero] at h1
    refine le_of_tendsto_of_tendsto h1 (((continuous_f M).tendsto _).comp (hpt u hu.le)) ?_
    have h2 : Tendsto (fun n => τ' (φ n) * u) atTop atTop := (hτ'.comp hφ').atTop_mul_const hu
    filter_upwards [h2.eventually_ge_atTop t₁] with n hn
    have h3 := hW.ratio_le hp ht₁ hn hf
    have h4 : (τ' (φ n) * u - t₁) ^ L ≤ growthBound p W t₁ (τ' (φ n) * u) := by
      calc _ = ∏ _l : Fin L, (τ' (φ n) * u - t₁) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.2 hn) fun l _ =>
            le_add_of_nonneg_right (schatten_nonneg _ _)
    have h5 := (mul_le_mul_of_nonneg_left h4 hJ.le).trans h3
    simp only [Function.comp]
    rw [net_smul, frob_smul_right]
    have h6 := hτ'0 (φ n)
    calc J * (u - (τ' (φ n))⁻¹ * t₁) ^ L = (τ' (φ n))⁻¹ ^ L * (J * (τ' (φ n) * u - t₁) ^ L) := by
          rw [mul_left_comm, ← mul_pow]; congr 2; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  have hYpos : ∀ u, 0 < u → 0 < frob M (net (Y u)) := fun u hu =>
    lt_of_lt_of_le (by positivity) (hYf u hu)
  have hYj : ∀ u, 0 < u → align p M (Y u) = j := by
    intro u hu
    have h1 := ((continuousAt_align hp0 (hYpos u hu).ne').tendsto).comp (hpt u hu.le)
    have h2 : Tendsto (fun n => τ' (φ n) * u) atTop atTop := (hτ'.comp hφ').atTop_mul_const hu
    have h3 : Tendsto (fun n => align p M (W (τ' (φ n) * u))) atTop (𝓝 j) := hj.comp h2
    refine tendsto_nhds_unique h1 (h3.congr fun n => ?_)
    have h6 := inv_pos.2 (hτ'0 (φ n))
    simp only [Function.comp]
    rw [align, align, net_smul, frob_smul_right]
    have h7 : ∏ l, schatten p (Matrix.of (((τ' (φ n))⁻¹ • W (τ' (φ n) * u)) l)) =
        (τ' (φ n))⁻¹ ^ L * ∏ l, schatten p (Matrix.of (W (τ' (φ n) * u) l)) := by
      have : ∀ l, schatten p (Matrix.of (((τ' (φ n))⁻¹ • W (τ' (φ n) * u)) l)) =
          (τ' (φ n))⁻¹ * schatten p (Matrix.of (W (τ' (φ n) * u) l)) := fun l =>
        schatten_smul hp0 h6.le (Matrix.of (W (τ' (φ n) * u) l))
      simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h7, mul_div_mul_left _ _ (by positivity)]
  obtain ⟨h1, h2⟩ := critical_of_const hL hp hY hY0 hYpos hYj
  refine ⟨φ, Y 1, hφ, h1, h2, ?_⟩
  have h3 := hpt 1 zero_le_one
  refine h3.congr' ?_
  filter_upwards [(hτ.comp hφ').eventually_ge_atTop 1] with n hn
  have : τ' (φ n) = τ (φ n) := max_eq_left hn
  rw [this, mul_one]

theorem approaches_of_seq {γ : ℝ → Layers h} {S : Set (Layers h)}
    (hγ : ∀ τ : ℕ → ℝ, Tendsto τ atTop atTop → ∃ (φ : ℕ → ℕ) (V : Layers h), StrictMono φ ∧ V ∈ S ∧
      Tendsto (fun n => γ (τ (φ n))) atTop (𝓝 V)) : Approaches γ S := by
  intro O hO hSO
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have h1 : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ γ t ∉ O := fun n => by
    obtain ⟨t, h1, h2⟩ := (hcon.and_eventually (eventually_ge_atTop (n : ℝ))).exists
    exact ⟨t, h2, h1⟩
  choose τ hτ1 hτ2 using h1
  obtain ⟨φ, V, hφ, hV, hlim⟩ := hγ τ (tendsto_atTop_mono hτ1 tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := (hlim.eventually (hO.mem_nhds (hSO hV))).exists
  exact hτ2 _ hn

/-- Lemma 3, with the value of the alignment in the limit. -/
theorem GFlow.approaches (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hf : 0 < frob M (net (W t₁))) {j : ℝ}
    (hj : Tendsto (fun t => align p M (W t)) atTop (𝓝 j)) :
    Approaches (fun t => t⁻¹ • W t) {V | V ∈ criticalSet p M ∧ align p M V = j} := by
  apply approaches_of_seq
  intro τ hτ
  obtain ⟨φ, V, h1, h2, h3, h4⟩ := hW.direction_limit hL hp ht₁ hf hj hτ
  exact ⟨φ, V, h1, ⟨h2, h3⟩, h4⟩

theorem Approaches.mono {γ : ℝ → Layers h} {S S' : Set (Layers h)} (hγ : Approaches γ S) (hS : S ⊆ S') :
    Approaches γ S' := fun O hO hS' => hγ O hO (hS.trans hS')

end

/-- **Theorem C1, monotone alignment and limits.** Let `L ≥ 2` and `1 < p < ∞`. The set `K` is compact.
Along every solution of the early flow with `⟨M, P(W(t₁))⟩ > 0` at a time `t₁ ≥ 0`, this quantity stays
positive and `J_p` is nondecreasing from `t₁` on, and `W(t) / t` approaches `K`. -/
theorem early_alignment_monotone {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0) (hp : 1 < p) :
    IsCompact (criticalSet (h := h) p M) ∧
    ∀ W : ℝ → Layers h, EarlyFlow p M W → ∀ t₁ : ℝ, 0 ≤ t₁ → 0 < frob M (net (W t₁)) →
      (∀ t : ℝ, t₁ ≤ t → 0 < frob M (net (W t))) ∧
      MonotoneOn (fun t => align p M (W t)) (Ici t₁) ∧
      Approaches (fun t => t⁻¹ • W t) (criticalSet p M) := by
  have hL0 : 0 < L := by omega
  have hp1 : (1 : ℝ≥0∞) < p := coe_gt hp
  refine ⟨isCompact_criticalSet hL0 hp1 M, fun W hW t₁ ht₁ hf => ?_⟩
  have hG := earlyFlow_iff_gflow.1 hW
  refine ⟨fun t ht => hG.frob_pos hp1 ht₁ ht hf, fun a ha b hb hab =>
    hG.align_le hp1 (ht₁.trans ha) hab (hG.frob_pos hp1 ht₁ ha hf), ?_⟩
  obtain ⟨j, hj, -⟩ := hG.exists_align_limit hL0 hp1 ht₁ hf
  exact (hG.approaches hL0 hp1 ht₁ hf hj).mono fun V hV => hV.1

end SchattenPDeepLinearCriticalExponents
