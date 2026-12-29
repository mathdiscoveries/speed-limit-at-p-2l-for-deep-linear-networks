/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Compression

/-!
# Theorem A

For `L ≥ 2`, `M ≠ 0` and widths at least the rank of `M`, the classification of the exponents in
`(1, ∞]` at which steepest descent attains the speed limit (Section 1 of the written proof). The
converse passes to a limit of projections of almost optimal solutions, shows that up to arrival
the limit is a ray through a member of the set `K`, and compares two formulas for the singular values.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

theorem speedLimit_pos (L : ℕ) {m n : ℕ} {p : ℝ≥0∞} (hp : p / (L : ℝ≥0∞) ≠ 0) {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M ≠ 0) : 0 < speedLimit L p M := Real.rpow_pos_of_pos (schatten_pos hp hM) _

theorem div_nat_ne_zero {p : ℝ≥0∞} (hp : p ≠ 0) (L : ℕ) : p / (L : ℝ≥0∞) ≠ 0 :=
  (ENNReal.div_pos hp (ENNReal.natCast_ne_top L)).ne'

theorem speedLimit_pow (hL : 0 < L) {m n : ℕ} (p : ℝ≥0∞) (M : Matrix (Fin m) (Fin n) ℝ) :
    speedLimit L p M ^ L = schatten (p / (L : ℝ≥0∞)) M := by
  rw [speedLimit, ← Real.rpow_natCast, ← Real.rpow_mul (schatten_nonneg _ _),
    one_div_mul_cancel (by exact_mod_cast hL.ne'), Real.rpow_one]

/-- Unfolds the two lower limits and the infimum in the definition of `R(p, L, M)`, from below. -/
theorem le_ratio {p : ℝ≥0∞} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hT : 0 < speedLimit L p M) (c : ℝ)
    (hc : 0 ≤ c)
    (H : ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ Wbar : Layers h, UnitStart p Wbar →
      ∀ W, Flow p M W → W 0 = ε • Wbar → ∀ t : ℝ, 0 ≤ t → schatten 2 (M - net (W t)) ≤ δ * schatten 2 M →
        c * speedLimit L p M ≤ t) : ENNReal.ofReal c ≤ attainmentRatio p M := by
  obtain ⟨δ₀, hδ₀, H⟩ := H
  rw [attainmentRatio]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  obtain ⟨ε₀, hε₀, H⟩ := H δ hδ
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hT).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hc]
  refine le_iInf fun Wbar => le_iInf fun hWbar => ?_
  rw [hittingTime]
  refine le_iInf fun W => le_iInf fun hW => le_iInf fun t => le_iInf fun ht => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (H ε hε Wbar hWbar W hW.1 hW.2 t t.2 ht)

/-- Unfolds the definition of `R(p, L, M)` from above. -/
theorem ratio_le {p : ℝ≥0∞} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hT : 0 < speedLimit L p M)
    (H : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ Wbar : Layers h, UnitStart p Wbar ∧
      ∃ W, Flow p M W ∧ W 0 = ε • Wbar ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ speedLimit L p M ∧ net (W t) = M) :
    attainmentRatio p M ≤ 1 := by
  obtain ⟨ε₀, hε₀, H⟩ := H
  rw [attainmentRatio]
  have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ), liminf (fun ε : ℝ =>
    (⨅ (Wbar : Layers h) (_ : UnitStart p Wbar), hittingTime p M ε δ Wbar) /
      ENNReal.ofReal (speedLimit L p M)) (𝓝[>] 0) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (⨅ (Wbar : Layers h) (_ : UnitStart p Wbar), hittingTime p M ε δ Wbar) /
        ENNReal.ofReal (speedLimit L p M) ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      obtain ⟨Wbar, h1, W, h2, h3, t, ht, htT, h4⟩ := H ε hε
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul]
      refine (iInf₂_le Wbar h1).trans ?_
      rw [hittingTime]
      refine (iInf₂_le W ⟨h2, h3⟩).trans ((iInf₂_le ⟨t, ht⟩ ?_).trans ?_)
      · change schatten 2 (M - net (W t)) ≤ _
        rw [h4, sub_self, schatten_zero (by norm_num)]
        exact mul_nonneg (le_of_lt hδ) (schatten_nonneg _ _)
      · exact (ENNReal.ofReal_eq_coe_nnreal ht).symm.trans_le (ENNReal.ofReal_le_ofReal htT)
    exact (liminf_le_liminf h1).trans (liminf_const _).le
  exact (liminf_le_liminf key).trans (liminf_const _).le

/-- Used for the limit of the products of almost optimal solutions. -/
theorem near_of_schatten {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {O : Set (Matrix (Fin m) (Fin n) ℝ)} (hO : O ∈ 𝓝 M) :
    ∃ ρ > (0 : ℝ), ∀ P, schatten 2 (M - P) ≤ ρ → P ∈ O := by
  by_contra! hcon
  choose P h1 h2 using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have h3 : Tendsto P atTop (𝓝 M) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rw [tendsto_iff_dist_tendsto_zero]
    have h4 : Tendsto (fun k : ℕ => √n * (1 / ((k : ℝ) + 1))) atTop (𝓝 (√n * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at h4
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) h4
    rw [dist_comm, Real.dist_eq]
    exact (abs_entry_le (p := 2) (by norm_num) (M - P k) i j).trans (mul_le_mul_of_nonneg_left (h1 k) (Real.sqrt_nonneg _))
  obtain ⟨k, hk⟩ := (h3.eventually hO).exists
  exact h2 k hk

theorem one_le_ratio (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M ≠ 0) : 1 ≤ attainmentRatio p M := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq := div_nat_ne_zero hp0 L
  have hT := speedLimit_pos L hq hM
  have hm : 0 < schatten 2 M := schatten_pos (by norm_num) hM
  have key : ∀ c ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal c ≤ attainmentRatio p M := by
    intro c hc
    refine le_ratio hT c hc.1.le ?_
    set c' := (c + 1) / 2 with hc'
    have hc1 : c < c' := by rw [hc']; linarith [hc.2]
    have hc2 : c' < 1 := by rw [hc']; linarith [hc.2]
    have hc0 : 0 < c' := hc.1.trans hc1
    have h1 : (c' * speedLimit L p M) ^ L < schatten (p / (L : ℝ≥0∞)) M := by
      rw [← speedLimit_pow hL]
      exact pow_lt_pow_left₀ (by nlinarith) (by positivity) hL.ne'
    obtain ⟨ρ, hρ, hnear⟩ := near_of_schatten ((continuous_schatten hq).continuousAt.eventually (lt_mem_nhds h1))
    refine ⟨ρ / schatten 2 M, by positivity, fun δ hδ => ⟨(c' - c) * speedLimit L p M,
      mul_pos (by linarith) hT, fun ε hε Wbar hWbar W hW hW0 t ht hhit => ?_⟩⟩
    have h2 := hnear (net (W t)) (hhit.trans (by
      calc δ * schatten 2 M ≤ ρ / schatten 2 M * schatten 2 M := mul_le_mul_of_nonneg_right hδ.2.le hm.le
        _ = ρ := div_mul_cancel₀ _ hm.ne'))
    have hG := flow_iff_gflow.1 hW
    have h3 : schatten (p / (L : ℝ≥0∞)) (net (W t)) ≤ (ε + t) ^ L := by
      refine (schatten_net_le hL hp0 (W t)).trans ?_
      calc ∏ l, schatten p (lay (W t) l) ≤ ∏ _l : Fin L, (ε + t) :=
            Finset.prod_le_prod₀ (fun l _ => schatten_nonneg _ _) fun l _ => by
              have h4 := (hG.speed hp).schatten_le hp le_rfl ht l
              have h5 : schatten p (lay (W 0) l) ≤ ε := by
                rw [hW0]
                have h6 : schatten p (lay (ε • Wbar) l) = ε * schatten p (lay Wbar l) :=
                  schatten_smul hp0 hε.1.le (lay Wbar l)
                rw [h6]
                calc _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (hWbar l) hε.1.le
                  _ = ε := mul_one ε
              linarith
        _ = _ := by simp
    have h4 := lt_of_pow_lt_pow_left₀ L (by linarith [hε.1]) (lt_of_lt_of_le h2 h3)
    have h5 := hε.2
    nlinarith
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  obtain ⟨hc3, hc4⟩ := hc2
  have hc5 : c < 1 := by rwa [ENNReal.ofReal_lt_one] at hc4
  have hc6 : 0 < c := by
    by_contra h0
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0)] at hc3
    exact not_lt_zero hc3
  exact hc3.trans_le (key c ⟨hc6, hc5⟩)

/-- The exponents and targets for which the limit is attained, by explicit solutions. -/
theorem ratio_le_one_of (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M ≠ 0) (hw : ∀ k, svdK M ≤ h k)
    (hcase : p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) :
    attainmentRatio p M ≤ 1 := by
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpp : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hq := div_nat_ne_zero hp0 L
  have hT := speedLimit_pos L hq hM
  have hr := svdK_pos_of_ne hM
  have hC := isCompactSVD_svd M
  set r := svdK M
  set s : Fin r → ℝ := fun i => sval M i with hs
  have hspos : ∀ i, 0 < s i := hC.2.2.2.1
  obtain ⟨Q, hQ, hQ0, hQL⟩ := exists_singular_frame hL0 hC (Function.Embedding.refl _) hw
  have hQ : IsSingularFrame M s Q := hQ
  have hMQ : M = dec (Q (Fin.last L)) s (Q 0) := by
    rw [hQ0, hQL]; exact hC.2.2.2.2
  set T := speedLimit L p M with hTd
  have hTL : T ^ L = schatten (p / (L : ℝ≥0∞)) M := speedLimit_pow hL0 _ _
  set σ : Fin r → ℝ := fun i => s i ^ (1 / (L : ℝ)) / T with hσd
  have hσ : ∀ i, 0 < σ i := fun i => div_pos (Real.rpow_pos_of_pos (hspos i) _) hT
  have hσL : ∀ i, T ^ L * σ i ^ L = s i := fun i => by
    rw [← mul_pow, hσd]
    simp only
    rw [mul_div_cancel₀ _ hT.ne', ← Real.rpow_natCast, ← Real.rpow_mul (hspos i).le, one_div_mul_cancel hLr.ne',
      Real.rpow_one]
  have hsum : ∑ i, σ i ^ (p : ℝ) = 1 := by
    have h1 : T ^ (p : ℝ) = ∑ i, s i ^ ((p : ℝ) / L) := by
      have h2 := schatten_rpow (p := (p : ℝ≥0∞) / L) hq (ENNReal.div_ne_top ENNReal.coe_ne_top (by exact_mod_cast hL0.ne')) M
      rw [toReal_div_nat, toReal_nn, sum_sval_svd M (f := fun x => x ^ ((p : ℝ) / L))
        (Real.zero_rpow (by positivity)), ← hTL, ← Real.rpow_natCast, ← Real.rpow_mul hT.le,
        mul_div_cancel₀ _ hLr.ne'] at h2
      exact h2
    have h3 : ∀ i, σ i ^ (p : ℝ) = s i ^ ((p : ℝ) / L) / T ^ (p : ℝ) := fun i => by
      rw [Real.div_rpow (Real.rpow_nonneg (hspos i).le _) hT.le, ← Real.rpow_mul (hspos i).le]
      congr 2; ring
    simp only [h3]
    rw [← Finset.sum_div, ← h1, div_self (Real.rpow_pos_of_pos hT _).ne']
  obtain ⟨f, hf, hfs⟩ : ∃ f : ℝ, 0 < f ∧ ∀ i, s i = f * σ i ^ ((p : ℝ) - L) := by
    rcases hcase with h2L | heq
    · refine ⟨T ^ L, by positivity, fun i => ?_⟩
      have : (p : ℝ) - L = (L : ℕ) := by rw [h2L]; push_cast; ring
      rw [this, Real.rpow_natCast, hσL]
    · refine ⟨s ⟨0, hr⟩ / σ ⟨0, hr⟩ ^ ((p : ℝ) - L), div_pos (hspos _) (Real.rpow_pos_of_pos (hσ _) _), fun i => ?_⟩
      have h1 : s i = s ⟨0, hr⟩ := heq _ _ (hspos i).ne' (hspos ⟨0, hr⟩).ne'
      have h2 : σ i = σ ⟨0, hr⟩ := by simp only [hσd, h1]
      rw [h1, h2, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hσ _) _).ne']
  have hQ' : IsSingularFrame M (fun i => f * σ i ^ ((p : ℝ) - L)) Q := by
    have : s = fun i => f * σ i ^ ((p : ℝ) - L) := funext hfs
    rwa [← this]
  set V := diagLayers Q fun _ => σ with hVd
  have hVK := (diag_critical hL hp hσ hsum hf hQ').1
  have hnet : T ^ L • net V = M := by
    rw [hVd, net_diag hL0 hQ.1, ← dec_smul]
    conv_rhs => rw [hMQ]
    congr 1; ext i; simp [hσL]
  refine ratio_le hT ⟨T, hT, fun ε hε => ⟨T⁻¹ • (T • V), ?_, _, ray_flow hL hp1 hVK hT hnet hε.1.le hε.2.le, ?_,
    T - ε, by linarith [hε.2], by linarith [hε.1], ?_⟩⟩
  · rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
    exact fun l => (criticalSet_schatten hL0 hp1 hVK l).le
  · simp only [add_zero, min_eq_left hε.2.le]
    rw [smul_smul T⁻¹, inv_mul_cancel₀ hT.ne', one_smul]
  · simp only [add_sub_cancel, min_self]
    rw [net_smul, hnet]

theorem ratio_top_le_one (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M ≠ 0) (hw : ∀ k, svdK M ≤ h k) : attainmentRatio ∞ M ≤ 1 := by
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hT := speedLimit_pos L (div_nat_ne_zero (by simp) L : (∞ : ℝ≥0∞) / (L : ℝ≥0∞) ≠ 0) hM
  have hr := svdK_pos_of_ne hM
  have hC := isCompactSVD_svd M
  set r := svdK M
  set s : Fin r → ℝ := fun i => sval M i with hs
  have hspos : ∀ i, 0 < s i := hC.2.2.2.1
  obtain ⟨Q, hQ, hQ0, hQL⟩ := exists_singular_frame hL0 hC (Function.Embedding.refl _) hw
  have hQ : IsSingularFrame M s Q := hQ
  have hMQ : M = dec (Q (Fin.last L)) s (Q 0) := by
    rw [hQ0, hQL]; exact hC.2.2.2.2
  set b : Fin r → ℝ := fun i => s i ^ (1 / (L : ℝ)) with hbd
  have hb : ∀ i, 0 < b i := fun i => Real.rpow_pos_of_pos (hspos i) _
  have hbL : ∀ i, b i ^ L = s i := fun i => by
    rw [hbd]; simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hspos i).le, one_div_mul_cancel hLr.ne', Real.rpow_one]
  have hTe : speedLimit L ∞ M = b ⟨0, hr⟩ := by rw [speedLimit, top_div_nat, schatten_top]
  have hbT : ∀ i, b i ≤ speedLimit L ∞ M := fun i => by
    rw [hTe]
    exact Real.rpow_le_rpow (hspos i).le (hC.2.2.1 (Fin.mk_le_mk.2 (Nat.zero_le _))) (by positivity)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε < b i := by
    rw [eventually_all]
    exact fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hb i))
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ratio_le hT ⟨ε₀, hε₀, fun ε hε => ⟨diagLayers Q fun _ _ => 1, fun l => ?_, _,
    top_flow hL hQ hb hbL hε.1.le, ?_, speedLimit L ∞ M, hT.le, le_rfl, ?_⟩⟩
  · change schatten ∞ (lay (diagLayers Q fun _ _ => 1) l) ≤ 1
    rw [lay_diagLayers, schatten_top, sval_zero_dec_le (hQ.1 _) (hQ.1 _) (fun _ => zero_le_one) zero_le_one]
    exact fun _ => le_rfl
  · have h1 := (diagLin Q).map_smul ε fun _ _ => 1
    rw [diagLin_apply, diagLin_apply] at h1
    rw [← h1]
    congr 1
    funext l i
    have := hsub hε i
    simp only [add_zero, Pi.smul_apply, smul_eq_mul, mul_one]
    exact min_eq_left (le_of_lt this)
  · rw [net_diag hL0 hQ.1]
    conv_rhs => rw [hMQ]
    congr 1
    ext i
    have : min (ε + speedLimit L ∞ M) (b i) = b i := min_eq_right (by linarith [hbT i, hε.1])
    simp [this, hbL]

/-- This replaces the appeal to strict convexity of the Schatten norms. -/
theorem straight_of_tight {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {Y : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hY : ∀ s t : ℝ, 0 ≤ s → s ≤ t → schatten p (Y t - Y s) ≤ t - s) (hY0 : Y 0 = 0) {T : ℝ} (hT : 0 < T)
    (hYT : schatten p (Y T) = T) : ∃ V, ∀ t ∈ Ioc 0 T, Y t = t • V := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨G, hG1, hG2⟩ := exists_norming hp1 (Y T)
  have hG0 : G ≠ 0 := by
    rintro rfl
    rw [frob_zero_left, hYT] at hG2
    exact hT.ne hG2
  refine ⟨sdir p G, fun t ht => ?_⟩
  have h1 : schatten p (Y t) ≤ t := by simpa [hY0] using hY 0 t le_rfl ht.1.le
  have h2 := frob_le_mul hp1 G (Y T - Y t)
  have h3 : dnorm p G * schatten p (Y T - Y t) ≤ 1 * (T - t) :=
    mul_le_mul hG1 (hY t T ht.1.le ht.2) (schatten_nonneg _ _) zero_le_one
  rw [frob_sub_right, hG2, hYT] at h2
  have h4 : t ≤ frob G (Y t) := by linarith
  have h5 : t⁻¹ • Y t = sdir p G := by
    refine eq_sdir hp1 ENNReal.coe_ne_top hG0 ?_ ?_
    · rw [schatten_smul hp0 (inv_pos.2 ht.1).le, inv_mul_le_iff₀ ht.1, mul_one]; exact h1
    · rw [frob_smul_right, le_inv_mul_iff₀ ht.1]
      nlinarith [ht.1]
  rw [← h5, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]

/-- The compactness argument in the auxiliary dimensions of the projection. -/
theorem gap_wide (hg : Compression.Wide h) (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M ≠ 0) (hp2 : p ≠ 2 * L) (hne : ∃ i j : ℕ, sval M i ≠ 0 ∧ sval M j ≠ 0 ∧ sval M i ≠ sval M j) :
    ∃ c : ℝ, 1 < c ∧ ∀ (g : Fin (L + 1) → ℕ) (e₀ : g 0 = h 0) (eL : g (Fin.last L) = h (Fin.last L)),
        ENNReal.ofReal c ≤ attainmentRatio (h := g) p (M.submatrix (Fin.cast eL) (Fin.cast e₀)) := by
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq := div_nat_ne_zero hp0 L
  have hT := speedLimit_pos L hq hM
  have hm : 0 < schatten 2 M := schatten_pos (by norm_num) hM
  set T := speedLimit L p M with hTd
  have hTL : T ^ L = schatten (p / (L : ℝ≥0∞)) M := speedLimit_pow hL0 _ _
  let a := T / 3
  let b := 2 * T / 3
  have ha : 0 < a := by unfold a; linarith
  have hab : a < b := by unfold a b; linarith
  have hb : b < T := by unfold b; linarith
  let f := Compression.reference M L T
  by_contra! hcon
  have hseq : ∀ n : ℕ, ∃ (ε : ℝ) (W : ℝ → Layers h) (t u : ℝ), ε ∈ Ioo 0 (1 / ((n : ℝ) + 1)) ∧
      Speed p W ∧ (∀ l, schatten p (lay (W 0) l) ≤ ε) ∧ 0 ≤ t ∧
      schatten 2 (M - net (W t)) ≤ 1 / ((n : ℝ) + 1) * schatten 2 M ∧ t < (1 + 1 / ((n : ℝ) + 1)) * T ∧
      u ∈ Icc a b ∧ (b-a) * (rate p M 1 (W u) - deriv f u) ≤
      (pot M 1 (W b) - pot M 1 (W a)) - (f b - f a) := by
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨g,e₀,eL,hg'⟩ := hcon (1 + 1 / ((n : ℝ) + 1)) (by linarith)
    let N := M.submatrix (Fin.cast eL) (Fin.cast e₀)
    have he : speedLimit L p N = T := (Compression.cast_target e₀ eL M 0 p L).1
    have he' : schatten 2 N = schatten 2 M := (Compression.cast_target e₀ eL M 0 p L).2.1
    have hN : 0 < speedLimit L p N := he.symm ▸ hT
    by_contra hno
    refine absurd (le_ratio (h := g) hN (1 + 1 / ((n : ℝ) + 1)) (by positivity) ⟨1 / ((n : ℝ) + 1), hn, fun δ hδ =>
      ⟨1 / ((n : ℝ) + 1), hn, fun ε hε Wbar hWbar W hW hW0 t ht hhit => ?_⟩⟩) (not_le.2 hg')
    rw [he]
    by_contra! hshort
    obtain ⟨Y,u,hY,hY0,hnet,hu,hr⟩ := Compression.candidate hp1 ENNReal.coe_ne_top e₀ eL hg M hW
      ha.le hab (Compression.smooth M L T) t
    refine hno ⟨ε,Y,t,u,hε,hY,fun l => (hY0 l).trans ?_,ht,?_,hshort,hu,hr⟩
    · rw [hW0]
      have hs : schatten p (lay (ε • Wbar) l) = ε * schatten p (lay Wbar l) :=
        schatten_smul hp0 hε.1.le (lay Wbar l)
      rw [hs]
      exact mul_le_of_le_one_right hε.1.le (hWbar l)
    · rw [hnet]
      rw [he'] at hhit
      exact hhit.trans (mul_le_mul_of_nonneg_right hδ.2.le hm.le)
  choose ε W t u hε hW hW0 ht hhit htT hu hr using hseq
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε0 : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun n => (hε n).1.le) (fun n => (hε n).2.le) hlim0
  have hstart : Tendsto (fun n => W n 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n => layBound h * ε n) atTop (𝓝 (layBound h * 0)) := hε0.const_mul _
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h1
    exact norm_le_of_schatten hp0 (hε n).1.le (hW0 n)
  obtain ⟨φ, Y, hφ, hS, hY0, hlim⟩ := exists_limit hp0 W (fun _ => 0) tendsto_const_nhds
    (fun _ => le_rfl) (fun n s t hs hst l => by rw [add_zero]; exact hW n s t hs hst l) 0 hstart
  have htb : ∀ n, t (φ n) ∈ Icc 0 (2 * T) := fun n => ⟨ht _, (htT _).le.trans (by
    have : 1 / ((φ n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (φ n)]
    nlinarith)⟩
  obtain ⟨t₀, ht₀, ψ, hψ, htlim⟩ := isCompact_Icc.tendsto_subseq htb
  have hnetT : net (Y t₀) = M := by
    have h1 : Tendsto (fun n => W (φ (ψ n)) (t (φ (ψ n)))) atTop (𝓝 (Y t₀)) := by
      refine TendstoUniformlyOn.tendsto_comp (f := Y) (s := Icc 0 (2 * T)) ?_
        ((hS.continuousOn hp0).mono (fun x hx => hx.1) t₀ ht₀)
        (tendsto_nhdsWithin_iff.2 ⟨htlim, Eventually.of_forall fun n => htb _⟩)
      exact fun u hu => (hψ.tendsto_atTop).eventually ((hlim (2 * T)) u hu)
    have h2 := ((continuous_net (h := h)).tendsto _).comp h1
    have h3 : Tendsto (fun n => net (W (φ (ψ n)) (t (φ (ψ n))))) atTop (𝓝 M) := by
      intro O hO
      obtain ⟨ρ, hρ, hnear⟩ := near_of_schatten hO
      have h4 : Tendsto (fun n => 1 / ((φ (ψ n) : ℝ) + 1) * schatten 2 M) atTop (𝓝 (0 * schatten 2 M)) :=
        (hlim0.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).mul_const _
      rw [zero_mul] at h4
      have h5 : ∀ᶠ n in atTop, net (W (φ (ψ n)) (t (φ (ψ n)))) ∈ O := by
        filter_upwards [h4.eventually (ge_mem_nhds hρ)] with n hn
        exact hnear _ ((hhit _).trans hn)
      exact h5
    exact tendsto_nhds_unique h2 h3
  have ht₀T : t₀ ≤ T := by
    have h1 : Tendsto (fun n => (1 + 1 / ((φ (ψ n) : ℝ) + 1)) * T) atTop (𝓝 ((1 + 0) * T)) :=
      ((hlim0.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).const_add 1).mul_const _
    rw [add_zero, one_mul] at h1
    exact le_of_tendsto_of_tendsto htlim h1 (Eventually.of_forall fun n => (htT _).le)
  have hYle : ∀ u, 0 ≤ u → ∀ l, schatten p (lay (Y u) l) ≤ u := fun u hu l => by
    have h1 := hS.schatten_le hp1 le_rfl hu l
    have h2 : lay (Y 0) l = 0 := by rw [hY0]; rfl
    rw [h2, schatten_zero hp0] at h1
    linarith
  -- the product inequality is an equality at the final time
  have hprod : T ^ L ≤ ∏ l, schatten p (lay (Y t₀) l) := by
    rw [hTL, ← hnetT]; exact schatten_net_le hL0 hp0 _
  have hall : ∀ l, T ≤ schatten p (lay (Y t₀) l) := by
    intro l
    by_contra! hlt
    refine absurd hprod (not_le.2 ?_)
    have hpos : ∀ i ∈ Finset.univ, 0 < schatten p (lay (Y t₀) i) := fun i _ => by
      refine schatten_pos hp0 fun h0 => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, schatten_zero hp0])] at hprod
      exact absurd hprod (not_le.2 (pow_pos hT L))
    calc ∏ l, schatten p (lay (Y t₀) l) < ∏ _l : Fin L, T :=
          Finset.prod_lt_prod₀ hpos (fun i _ => (hYle t₀ ht₀.1 i).trans ht₀T) ⟨l, Finset.mem_univ l, hlt⟩
      _ = T ^ L := by simp
  have ht₀e : t₀ = T := le_antisymm ht₀T ((hall ⟨0, hL0⟩).trans (hYle t₀ ht₀.1 _))
  subst ht₀e
  -- the limit curve is a ray
  have hray : ∀ l, ∃ V, ∀ u ∈ Ioc 0 T, lay (Y u) l = u • V := fun l =>
    straight_of_tight hp (Y := fun u => lay (Y u) l) (fun s t hs hst => hS s t hs hst l) (by rw [hY0]; rfl) hT
      (le_antisymm (hYle T hT.le l) (hall l))
  choose V₀ hV₀ using hray
  set V : Layers h := fun l => V₀ l with hVd
  have hYV : ∀ u ∈ Ioc 0 T, Y u = u • V := fun u hu => funext fun l => hV₀ l u hu
  have hnetV : T ^ L • net V = M := by rw [← net_smul, ← hYV T ⟨hT, le_rfl⟩, hnetT]
  have hVle : ∀ l, schatten p (lay V l) ≤ 1 := fun l => by
    have h1 := hYle T hT.le l
    rw [hYV T ⟨hT, le_rfl⟩] at h1
    have h2 : schatten p (lay (T • V) l) = T * schatten p (lay V l) := schatten_smul hp0 hT.le (lay V l)
    rw [h2] at h1
    exact (mul_le_iff_le_one_right hT).1 h1
  -- the ray points to an element of the critical set
  have hfV : 0 < frob M (net V) := by
    have h1 : frob M M = T ^ L * frob M (net V) := by rw [← frob_smul_right, hnetV]
    have h2 : 0 < frob M M := by rw [frob_self_eq_sq]; positivity
    rw [h1] at h2
    exact (mul_pos_iff_of_pos_left (pow_pos hT L)).1 h2
  have hVK : V ∈ criticalSet p M := by
    obtain ⟨u, hu, hst⟩ := Compression.recover hp1 M ha hab hb
      (W := fun n => W (φ n)) (u := fun n => u (φ n)) (fun n => hu _) (fun n => hr _)
      hS (hlim T) hYV hnetV hVle
    refine (mem_criticalSet_iff hL0 hp1).2 ⟨hfV, fun l => ⟨hVle l, ?_⟩⟩
    have h2 := ((isSteepest_iff_dnorm hp1 _ _ l (V l)).1 (hst l)).2
    have h6 : res M 1 (u • V) = (1 - (u / T) ^ L) • M := by
      rw [res, net_smul, one_smul, sub_smul, one_smul]
      congr 1
      conv_rhs => rw [← hnetV]
      rw [smul_smul, div_pow, div_mul_cancel₀ _ (pow_pos hT L).ne']
    have h7 : 0 < 1 - (u / T) ^ L :=
      sub_pos.2 (pow_lt_one₀ (div_pos hu.1 hT).le ((div_lt_one hT).2 hu.2) hL0.ne')
    rw [hYV u ⟨hu.1, hu.2.le⟩, h6, grad_res_smul, grad_smul, dnorm_smul hp1 h7.le,
      dnorm_smul hp1 (pow_pos hu.1 _).le, frob_smul_left, frob_smul_left] at h2
    have h8 := le_of_mul_le_mul_left (le_of_mul_le_mul_left h2 h7) (pow_pos hu.1 _)
    exact h8.trans (frob_grad_lay M V l).le
  -- the description of the critical set compares two formulas for the singular values
  obtain ⟨k, σ, Q, hk, hσ, hs, hVQ, hQ⟩ := critical_diag hL0 hp hVK
  have hMd : M = dec (Q (Fin.last L)) (fun i => T ^ L * σ i ^ L) (Q 0) := by
    conv_lhs => rw [← hnetV, hVQ, net_diag hL0 hQ.1, ← dec_smul]
    simp
  have hrel : ∀ i, frob M (net V) * σ i ^ ((p : ℝ) - L) = T ^ L * σ i ^ L := by
    have h1 := hQ.2.1
    have h2 : M * Q 0 = Q (Fin.last L) * Matrix.diagonal fun i => T ^ L * σ i ^ L :=
      (congrArg (fun Z => Z * Q 0) hMd).trans (dec_mul_frame (hQ.1 0) _)
    rw [h2] at h1
    have h3 := congrArg (fun Z => (Q (Fin.last L))ᵀ * Z) h1
    simp only [← Matrix.mul_assoc, hQ.1, Matrix.one_mul] at h3
    intro i
    have := congrFun (congrFun h3 i) i
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at this
    exact this.symm
  have hpow : ∀ i, σ i ^ ((p : ℝ) - 2 * L) = T ^ L / frob M (net V) := fun i => by
    rw [eq_div_iff hfV.ne', mul_comm]
    have h1 : σ i ^ ((p : ℝ) - L) = σ i ^ ((p : ℝ) - 2 * L) * σ i ^ L := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hσ i)]; congr 1; ring
    have h2 := hrel i
    rw [h1, ← mul_assoc] at h2
    exact mul_right_cancel₀ (pow_pos (hσ i) L).ne' h2
  have hexp : (p : ℝ) - 2 * L ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hp2
  have hconst : ∀ i j, σ i = σ j := fun i j => by
    have h1 := (hpow i).trans (hpow j).symm
    exact (Real.rpow_left_inj (hσ i).le (hσ j).le hexp).1 h1
  obtain ⟨a, b, ha, hb, hab⟩ := hne
  have hval : ∀ a, sval M a ≠ 0 → sval M a = T ^ L * σ ⟨0, hk⟩ ^ L := by
    intro a ha
    have h1 := sval_dec (hQ.1 (Fin.last L)) (hQ.1 0) (a := fun i => T ^ L * σ i ^ L)
      (fun i => (mul_pos (pow_pos hT L) (pow_pos (hσ i) L)).le) (fun i j _ => by simp only [hconst i j, le_refl]) a
    rw [← hMd] at h1
    by_cases hak : a < k
    · rw [h1, dite_eq_left hak, hconst ⟨a, hak⟩ ⟨0, hk⟩]
    · rw [dite_eq_right hak] at h1; exact absurd h1 ha
  exact hab ((hval a ha).trans (hval b hb).symm)

/-- The common lower bound uses the auxiliary dimensions only in its proof. -/
theorem uniform_gap (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M ≠ 0) (hp2 : p ≠ 2 * L) (hne : ∃ i j : ℕ, sval M i ≠ 0 ∧ sval M j ≠ 0 ∧ sval M i ≠ sval M j) :
    ∃ c : ℝ, 1 < c ∧ ∀ (g : Fin (L + 1) → ℕ) (e₀ : g 0 = h 0) (eL : g (Fin.last L) = h (Fin.last L)),
        ENNReal.ofReal c ≤ attainmentRatio (h := g) p (M.submatrix (Fin.cast eL) (Fin.cast e₀)) := by
  let g : Fin (L+1) → ℕ := fun i => if i = 0 ∨ i = Fin.last L then h i else 4 * h 0 + h (Fin.last L)
  have e₀ : g 0 = h 0 := by simp [g]
  have eL : g (Fin.last L) = h (Fin.last L) := by simp [g]
  have hg : Compression.Wide g := by intro i hi hj; simp [g, hi, hj]
  let N := M.submatrix (Fin.cast eL) (Fin.cast e₀)
  have hcast {m n d k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (e : d = m) (e' : k = n) :
      (A.submatrix (Fin.cast e) (Fin.cast e') ≠ 0 ↔ A ≠ 0) ∧
      ∀ i, sval (A.submatrix (Fin.cast e) (Fin.cast e')) i = sval A i := by
    subst d k
    exact ⟨Iff.rfl, fun _ => rfl⟩
  have hn : N ≠ 0 := (hcast M eL e₀).1.mpr hM
  obtain ⟨c,hc,hs⟩ := gap_wide hg hL hp hn hp2 (by
    unfold N; simp only [(hcast M eL e₀).2]; exact hne)
  refine ⟨c,hc,fun h' e₁ e₂ => ?_⟩
  have he : N.submatrix (Fin.cast (e₂.trans eL.symm)) (Fin.cast (e₁.trans e₀.symm)) =
      M.submatrix (Fin.cast e₂) (Fin.cast e₁) := by
    ext i j
    simp [N]
  have r := hs h' (e₁.trans e₀.symm) (e₂.trans eL.symm)
  rwa [he] at r

/-- The converse in Theorem A. -/
theorem exists_gt_one (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M ≠ 0) (hp2 : p ≠ 2 * L) (hne : ∃ i j : ℕ, sval M i ≠ 0 ∧ sval M j ≠ 0 ∧ sval M i ≠ sval M j) :
    ∃ c : ℝ, 1 < c ∧ ENNReal.ofReal c ≤ attainmentRatio p M := by
  obtain ⟨c,hc,hs⟩ := uniform_gap hL hp hM hp2 hne
  exact ⟨c,hc,hs h rfl rfl⟩

end

/-- **Theorem A.** Let `L ≥ 2`, `M ≠ 0`, and let all widths be at least the rank of `M`. The number `R(p,
L, M)` is at least `1` for `1 < p ≤ ∞`. For `1 < p < ∞` it is `1` if and only if `p = 2 L` or all nonzero
singular values of `M` are equal; if neither holds, one real `c > 1` bounds the ratio from below
for all hidden widths simultaneously. For `p = ∞` it is `1`. -/
theorem speed_limit_attained_iff {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k) :
    (∀ p : ℝ≥0∞, 1 < p → 1 ≤ attainmentRatio p M) ∧
    (∀ p : ℝ≥0, 1 < p → (attainmentRatio p M = 1 ↔
      p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j)) ∧
    (∀ p : ℝ≥0, 1 < p → p ≠ 2 * L →
      (∃ i j : ℕ, sval M i ≠ 0 ∧ sval M j ≠ 0 ∧ sval M i ≠ sval M j) →
        ∃ c : ℝ, 1 < c ∧ ENNReal.ofReal c ≤ attainmentRatio p M ∧
          ∀ (g : Fin (L + 1) → ℕ) (e₀ : g 0 = h 0) (eL : g (Fin.last L) = h (Fin.last L)),
            ENNReal.ofReal c ≤ attainmentRatio (h := g) p (M.submatrix (Fin.cast eL) (Fin.cast e₀))) ∧
    attainmentRatio ∞ M = 1 := by
  have hL0 : 0 < L := by omega
  have hr := (isCompactSVD_svd M).rank_eq
  rw [hr] at hw
  refine ⟨fun p hp => one_le_ratio hL0 hp hM, fun p hp => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun p hp h1 h2 =>
    (uniform_gap hL hp hM h1 h2).imp fun _ h => ⟨h.1, h.2 _ rfl rfl, h.2⟩, le_antisymm (ratio_top_le_one hL hM hw) (one_le_ratio hL0 (by simp) hM)⟩
  · by_contra! h2
    obtain ⟨c, hc, h3⟩ := exists_gt_one hL hp hM h2.1 h2.2
    rw [h1, ENNReal.ofReal_le_one] at h3
    linarith
  · exact le_antisymm (ratio_le_one_of hL hp hM hw h1) (one_le_ratio hL0 (coe_gt hp) hM)

end SchattenPDeepLinearCriticalExponents
