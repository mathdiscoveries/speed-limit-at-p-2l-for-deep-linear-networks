/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.TraceHit

/-!
# Attainment from one start and at exact unit speed

For `L ≥ 2`, `M ≠ 0` and widths at least the rank of `M`. Theorem A with the infimum over the starts
outside the two lower limits, for `1 < p < ∞`; the endpoint `p = 1`, where the limit is attained for
every `M`; and solutions that attain the limit and move with speed exactly one in every layer at almost
every time before they reach `M`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem ratio_le_startRatio (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {Wbar : Layers h}
    (hW : UnitStart p Wbar) : attainmentRatio p M ≤ startRatio p M Wbar :=
  liminf_le_liminf (Eventually.of_forall fun _ => liminf_le_liminf (Eventually.of_forall fun _ =>
    ENNReal.div_le_div_right (iInf₂_le Wbar hW) _))

/-- `one_le_ratio` asks for `p > 1`; this covers `p = 1` too. -/
theorem one_le_ratio_of_one_le (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) : 1 ≤ attainmentRatio p M := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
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
    have h3 : schatten (p / (L : ℝ≥0∞)) (net (W t)) ≤ (ε + t) ^ L := by
      refine net_le_of_unitSpeed hL hp hW.1 (flow_iff_gflow.1 hW).hasUnitSpeed (fun l => ?_) ht
      rw [hW0]
      have h6 : schatten p (lay (ε • Wbar) l) = ε * schatten p (lay Wbar l) :=
        schatten_smul hp0 hε.1.le (lay Wbar l)
      rw [h6]
      exact mul_le_of_le_one_right hε.1.le (hWbar l)
    have h4 := lt_of_pow_lt_pow_left₀ L (by linarith [hε.1]) (lt_of_lt_of_le h2 h3)
    have h5 := hε.2
    nlinarith
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨c, hc1, hc3, hc4⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  have hc5 : c < 1 := by rwa [ENNReal.ofReal_lt_one] at hc4
  have hc6 : 0 < c := by
    by_contra h0
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0)] at hc3
    exact not_lt_zero hc3
  exact hc3.trans_le (key c ⟨hc6, hc5⟩)

/-- Unfolds the definition of `R(p, L, M; W̄)` from above. -/
theorem startRatio_le {p : ℝ≥0∞} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Wbar : Layers h} (H : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ε < speedLimit L p M ∧
      ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = ε • Wbar ∧ net (W (speedLimit L p M - ε)) = M) :
    startRatio p M Wbar ≤ 1 := by
  obtain ⟨ε₀, hε₀, H⟩ := H
  rw [startRatio]
  have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ), liminf (fun ε : ℝ =>
      hittingTime p M ε δ Wbar / ENNReal.ofReal (speedLimit L p M)) (𝓝[>] 0) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), hittingTime p M ε δ Wbar / ENNReal.ofReal (speedLimit L p M) ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      obtain ⟨hεT, W, h2, h3, h4⟩ := H ε hε
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul, hittingTime]
      have ht : 0 ≤ speedLimit L p M - ε := by linarith
      refine (iInf₂_le W ⟨h2, h3⟩).trans ((iInf₂_le ⟨_, ht⟩ ?_).trans ?_)
      · change schatten 2 (M - net (W (speedLimit L p M - ε))) ≤ _
        rw [h4, sub_self, schatten_zero (by norm_num)]
        exact mul_nonneg (le_of_lt hδ) (schatten_nonneg _ _)
      · exact (ENNReal.ofReal_eq_coe_nnreal ht).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith [hε.1]))
    exact (liminf_le_liminf h1).trans (liminf_const _).le
  exact (liminf_le_liminf key).trans (liminf_const _).le

/-! ### The attaining solutions -/

/-- The start and the solutions of `ratio_le_one_of`, which does not record that the start is fixed. -/
theorem ray_solution (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M ≠ 0) (hw : ∀ k, svdK M ≤ h k)
    (hcase : p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) :
    ∃ Wbar : Layers h, UnitStart p Wbar ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ε < speedLimit L p M ∧
      ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = ε • Wbar ∧ net (W (speedLimit L p M - ε)) = M := by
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
  refine ⟨V, fun l => (criticalSet_schatten hL0 hp1 hVK l).le, T, hT, fun ε hε => ⟨hε.2, _,
    ray_flow hL hp1 hVK hT hnet hε.1.le hε.2.le, ?_, ?_⟩⟩
  · simp only [add_zero, min_eq_left hε.2.le]; rfl
  · simp only [add_sub_cancel, min_self]
    rw [net_smul, hnet]

/-- The start and the solutions of `ratio_top_le_one`, which does not record that the start is fixed. -/
theorem top_solution (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0)
    (hw : ∀ k, svdK M ≤ h k) :
    ∃ Wbar : Layers h, UnitStart ∞ Wbar ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ε < speedLimit L ∞ M ∧
      ∃ W : ℝ → Layers h, Flow ∞ M W ∧ W 0 = ε • Wbar ∧ net (W (speedLimit L ∞ M - ε)) = M := by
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
  refine ⟨diagLayers Q fun _ _ => 1, fun l => ?_, ε₀, hε₀, fun ε hε => ⟨(hsub hε ⟨0, hr⟩).trans_eq hTe.symm, _,
    top_flow hL hQ hb hbL hε.1.le, ?_, ?_⟩⟩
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
    have : min (speedLimit L ∞ M) (b i) = b i := min_eq_right (hbT i)
    simp [this, hbL]

/-! ### Exact unit speed -/

/-- Used for the first part of `attained_at_exact_unit_speed`. -/
theorem steepest_norm_eq_one {p : ℝ≥0∞} (hp : p ≠ 0) {R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : Layers h} {l : Fin L} {X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ} (hX : IsSteepest p R W l X)
    (hne : ∃ Y, layerPairing R W l Y ≠ 0) : schatten p (Matrix.of X) = 1 := by
  obtain ⟨Y, hY⟩ := hne
  rw [layerPairing_eq] at hY
  rw [isSteepest_iff] at hX
  obtain ⟨h1, h2⟩ := hX
  set G := grad R W l
  have h3 : ∃ Z : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ, 0 < frob G Z := by
    rcases lt_or_gt_of_ne hY with h | h
    · exact ⟨-Matrix.of Y, by rw [frob_neg_right]; linarith⟩
    · exact ⟨_, h⟩
  obtain ⟨Z, hZ⟩ := h3
  have hZ0 : Z ≠ 0 := by rintro rfl; rw [frob_zero_right] at hZ; exact lt_irrefl _ hZ
  have hn := schatten_pos hp hZ0
  have hscale : ∀ A : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ, 0 < schatten p A →
      (schatten p A)⁻¹ * frob G A ≤ frob G (Matrix.of X) := fun A hA => by
    have := h2 ((schatten p A)⁻¹ • A) (by
      rw [schatten_smul hp (inv_nonneg.2 hA.le), inv_mul_cancel₀ hA.ne'])
    change frob G ((schatten p A)⁻¹ • A) ≤ _ at this
    rwa [frob_smul_right] at this
  have h4 : 0 < frob G (Matrix.of X) := (mul_pos (inv_pos.2 hn) hZ).trans_le (hscale Z hn)
  have hX0 : Matrix.of X ≠ 0 := by intro h0; rw [h0, frob_zero_right] at h4; exact lt_irrefl _ h4
  have h5 := schatten_pos hp hX0
  have h6 := hscale _ h5
  refine le_antisymm h1 ?_
  rw [inv_mul_le_iff₀ h5] at h6
  exact (le_mul_iff_one_le_left h4).1 h6

/-- Dual vectors for every `p ≥ 1`; `exists_norming` asks for `p > 1`. -/
theorem exists_dual {p : ℝ≥0∞} (hp : 1 ≤ p) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ G : Matrix (Fin m) (Fin n) ℝ, frob G X = schatten p X ∧ ∀ Y, frob G Y ≤ schatten p Y := by
  rcases hp.eq_or_lt with rfl | hp
  · obtain ⟨h1, h2⟩ := sdir_spec (p := ∞) (by simp) X
    rw [schatten_top] at h1
    refine ⟨sdir ∞ X, by rw [frob_comm, h2, dnorm_eq_schatten_one], fun Y => (frob_le_sval_zero _ Y).trans ?_⟩
    exact mul_le_of_le_one_left (schatten_nonneg _ _) h1
  · obtain ⟨G, h1, h2⟩ := exists_norming hp X
    exact ⟨G, h2, fun Y => (frob_le_mul hp G Y).trans (mul_le_of_le_one_left (schatten_nonneg _ _) h1)⟩

/-- Gives the exact speed of the solutions in `attaining_solution`, for part 2 of
`attained_at_exact_unit_speed`. -/
theorem exact_speed_of_hit (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 ≤ p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M ≠ 0) {ε : ℝ} {W : ℝ → Layers h} (hW : IsPath W) (hs : HasUnitSpeed p W)
    (h0 : ∀ l, schatten p (lay (W 0) l) ≤ ε) (hT : 0 ≤ speedLimit L p M - ε)
    (hhit : net (W (speedLimit L p M - ε)) = M) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 (speedLimit L p M - ε))), ∀ l, schatten p (Matrix.of (velocity W t l)) = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hS := speedLimit_pos L (div_nat_ne_zero hp0 L) hM
  set S := speedLimit L p M with hSd
  set T := S - ε with hTd
  have hle : ∀ l, schatten p (lay (W T) l) ≤ S := fun l => by
    linarith [schatten_le_of_unitSpeed hp hW hs hT l, h0 l]
  have hprod : S ^ L ≤ ∏ l, schatten p (lay (W T) l) := by
    rw [hSd, speedLimit_pow hL]
    conv_lhs => rw [← hhit]
    exact schatten_net_le hL hp0 _
  have hge : ∀ l, S ≤ schatten p (lay (W T) l) := by
    intro l
    by_contra! hlt
    refine absurd hprod (not_le.2 ?_)
    have hpos : ∀ i ∈ Finset.univ, 0 < schatten p (lay (W T) i) := fun i _ => by
      refine schatten_pos hp0 fun h1 => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1, schatten_zero hp0])] at hprod
      exact absurd hprod (not_le.2 (pow_pos hS L))
    calc ∏ l, schatten p (lay (W T) l) < ∏ _l : Fin L, S :=
          Finset.prod_lt_prod₀ hpos (fun i _ => hle i) ⟨l, Finset.mem_univ l, hlt⟩
      _ = S ^ L := by simp
  rw [ae_all_iff]
  intro l
  obtain ⟨G, hG1, hG2⟩ := exists_dual hp (lay (W T) l)
  set f : ℝ → ℝ := fun t => frob G (lay (W t) l) with hf
  have hac : IsAC f := isAC_frob (A := fun _ => G) (fun i j => IsAC.const _) (fun i j => hW.entry l i j)
  have hd : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), deriv f t ≤ schatten p (lay (velocity W t) l) ∧
      schatten p (lay (velocity W t) l) ≤ 1 := by
    filter_upwards [hW.ae_hasDerivAt, hs] with t ht hst
    have h1 := hasDerivAt_frob (A := fun _ => G) (A' := 0) (B := fun s => lay (W s) l)
      (B' := lay (velocity W t) l) (fun i j => hasDerivAt_const t (G i j)) (ht l)
    refine ⟨?_, hst l⟩
    rw [hf, h1.deriv, frob_zero_left, zero_add]
    exact hG2 _
  have hac' := hac.on le_rfl hT
  have hi : IntervalIntegrable (fun t => 1 - deriv f t) volume 0 T :=
    intervalIntegrable_const.sub hac'.intervalIntegrable_deriv
  have hd' := (ae_restrict_iff' measurableSet_Ici).1 hd
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) T)), 0 ≤ 1 - deriv f t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hd'] with t ht hmem
    obtain ⟨h1, h2⟩ := ht hmem.1.le
    linarith
  have hzero : ∫ t in (0 : ℝ)..T, (1 - deriv f t) = 0 := by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg_of_ae_restrict hT ?_)
    · rw [intervalIntegral.integral_sub intervalIntegrable_const hac'.intervalIntegrable_deriv,
        hac'.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have h1 : f T = schatten p (lay (W T) l) := hG1
      have h2 : f 0 ≤ ε := (hG2 _).trans (h0 l)
      linarith [hge l]
    · rwa [Measure.restrict_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))] at hnn
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT hnn hi] at hzero
  have hz := (ae_restrict_iff' measurableSet_Ioc).1 hzero
  rw [ae_restrict_iff' measurableSet_Ico]
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hd', hz, hne] with t h1 h2 h3 hmem
  have h4 : 1 - deriv f t = 0 := h2 ⟨lt_of_le_of_ne hmem.1 (Ne.symm h3), hmem.2.le⟩
  obtain ⟨h5, h6⟩ := h1 hmem.1
  exact le_antisymm h6 (by linarith)

/-! ### The theorems -/

/-- All attaining solutions together. -/
theorem attaining_solution (hL : 2 ≤ L) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) (hw : ∀ k, svdK M ≤ h k)
    (hcase : p = 1 ∨ p = ∞ ∨ p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) :
    ∃ Wbar : Layers h, UnitStart p Wbar ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ε < speedLimit L p M ∧
      ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = ε • Wbar ∧ net (W (speedLimit L p M - ε)) = M := by
  rcases hp.eq_or_lt with rfl | hp1
  · exact trace_solution hL hM hw
  by_cases ht : p = ∞
  · subst ht; exact top_solution hL hM hw
  lift p to ℝ≥0 using ht
  refine ray_solution hL (by exact_mod_cast hp1) hM hw ?_
  rcases hcase with h1 | h1 | h1 | h1
  · exact absurd h1 hp1.ne'
  · exact absurd h1 ENNReal.coe_ne_top
  · exact Or.inl (by exact_mod_cast h1)
  · exact Or.inr h1

/-- **Theorem A for fixed starts.** Let `L ≥ 2`, `M ≠ 0`, and let all widths be at least the rank of
`M`. For every start `W̄` with `‖W̄_l‖_p ≤ 1` for all `l` the number `R(p, L, M; W̄)` is at least `1`, for
`1 ≤ p ≤ ∞`. For `1 < p < ∞` the infimum of `R(p, L, M; W̄)` over these starts is `1` if and only if
`p = 2 L` or all nonzero singular values of `M` are equal. If one of the two holds, one of these starts has
`R(p, L, M; W̄) = 1`. If neither holds, some real `c > 1` is a lower bound for all of them. -/
theorem speed_limit_attained_from_fixed_start {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k) :
    (∀ p : ℝ≥0∞, 1 ≤ p → ∀ Wbar : Layers h, UnitStart p Wbar → 1 ≤ startRatio p M Wbar) ∧
    (∀ p : ℝ≥0, 1 < p → ((⨅ (Wbar : Layers h) (_ : UnitStart p Wbar), startRatio p M Wbar) = 1 ↔
      p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j)) ∧
    (∀ p : ℝ≥0, 1 < p → (p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) →
      ∃ Wbar : Layers h, UnitStart p Wbar ∧ startRatio p M Wbar = 1) ∧
    (∀ p : ℝ≥0, 1 < p → p ≠ 2 * L →
      (∃ i j : ℕ, sval M i ≠ 0 ∧ sval M j ≠ 0 ∧ sval M i ≠ sval M j) →
        ∃ c : ℝ, 1 < c ∧ ∀ Wbar : Layers h, UnitStart p Wbar → ENNReal.ofReal c ≤ startRatio p M Wbar) := by
  have hL0 : 0 < L := by omega
  rw [(isCompactSVD_svd M).rank_eq] at hw
  have h1 : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ Wbar : Layers h, UnitStart p Wbar → 1 ≤ startRatio p M Wbar :=
    fun p hp Wbar hW => (one_le_ratio_of_one_le hL0 hp hM).trans (ratio_le_startRatio p M hW)
  have h2 : ∀ p : ℝ≥0, 1 < p → (p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) →
      ∃ Wbar : Layers h, UnitStart p Wbar ∧ startRatio p M Wbar = 1 := fun p hp hcase => by
    obtain ⟨Wbar, h3, h4⟩ := ray_solution hL hp hM hw hcase
    exact ⟨Wbar, h3, le_antisymm (startRatio_le h4)
      (h1 p (coe_gt hp).le Wbar h3)⟩
  have h3 : ∀ p : ℝ≥0, 1 < p → p ≠ 2 * L →
      (∃ i j : ℕ, sval M i ≠ 0 ∧ sval M j ≠ 0 ∧ sval M i ≠ sval M j) →
        ∃ c : ℝ, 1 < c ∧ ∀ Wbar : Layers h, UnitStart p Wbar → ENNReal.ofReal c ≤ startRatio p M Wbar :=
    fun p hp hp2 hne => by
      obtain ⟨c, hc, h4⟩ := exists_gt_one hL hp hM hp2 hne
      exact ⟨c, hc, fun Wbar hW => h4.trans (ratio_le_startRatio p M hW)⟩
  refine ⟨h1, fun p hp => ⟨fun h4 => ?_, fun h4 => ?_⟩, h2, h3⟩
  · by_contra! h5
    obtain ⟨c, hc, h6⟩ := h3 p hp h5.1 h5.2
    have h7 : ENNReal.ofReal c ≤ 1 := h4 ▸ le_iInf₂ h6
    rw [ENNReal.ofReal_le_one] at h7
    linarith
  · obtain ⟨Wbar, h5, h6⟩ := h2 p hp h4
    exact le_antisymm ((iInf₂_le Wbar h5).trans h6.le) (le_iInf₂ (h1 p (coe_gt hp).le))

/-- **The endpoint `p = 1`.** Let `L ≥ 2`, `M ≠ 0`, and let all widths be at least the rank of `M`. For
`p = 1` the speed limit holds as for `p > 1`: a path whose layers start with trace norm at most `ε`
and move with speed at most one in the trace norm reaches `M` no earlier than `T_1^* - ε`. But descent
attains it for every `M`: the number `R(1, L, M)` is `1`, and one start `W̄` with `‖W̄_l‖_1 ≤ 1` for all `l`
has `R(1, L, M; W̄) = 1`. So the equivalence of Theorem A, which is for `1 < p < ∞`, is false for `p = 1` if
`M` has two different nonzero singular values. -/
theorem trace_norm_attains_speed_limit {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k) :
    (∀ ε : ℝ, ∀ W : ℝ → Layers h, IsPath W → HasUnitSpeed 1 W → (∀ l, schatten 1 (Matrix.of (W 0 l)) ≤ ε) →
      ∀ T : ℝ, 0 ≤ T → net (W T) = M → speedLimit L 1 M - ε ≤ T) ∧
    attainmentRatio 1 M = 1 ∧
    ∃ Wbar : Layers h, UnitStart 1 Wbar ∧ startRatio 1 M Wbar = 1 := by
  have hL0 : 0 < L := by omega
  rw [(isCompactSVD_svd M).rank_eq] at hw
  obtain ⟨Wbar, h1, h2⟩ := trace_solution hL hM hw
  have h3 := startRatio_le h2
  have h4 := one_le_ratio_of_one_le hL0 le_rfl hM
  have h5 := ratio_le_startRatio 1 M h1
  exact ⟨fun ε W hW hs h0 T hT hTM => speedLimit_le_of_hit hL0 le_rfl hW hs h0 hT hTM,
    le_antisymm (h5.trans h3) h4, Wbar, h1, le_antisymm h3 (h4.trans h5)⟩

/-- **Exact unit speed.** Let `L ≥ 2`, `M ≠ 0`, let all widths be at least the rank of `M`, and let `1 ≤ p
≤ ∞`.
1. Along every solution of the flow, at almost every time `t ≥ 0`, each layer whose gradient is not zero
   moves with speed exactly one in the Schatten-`p` norm.
2. If `p = 1`, `p = ∞`, `p = 2 L`, or all nonzero singular values of `M` are equal, there is one start `W̄`
   with `‖W̄_l‖_p ≤ 1` for all `l` such that for every small `ε > 0` some solution from `ε W̄` has the product
   `M` at the time `T_p^* - ε > 0`, and at almost every earlier time `t ≥ 0` all its layers move with speed
   exactly one. -/
theorem attained_at_exact_unit_speed {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (∀ W : ℝ → Layers h, Flow p M W → ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l,
      (∃ X, layerPairing (M - net (W t)) (W t) l X ≠ 0) → schatten p (Matrix.of (velocity W t l)) = 1) ∧
    ((p = 1 ∨ p = ∞ ∨ p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) →
      ∃ Wbar : Layers h, UnitStart p Wbar ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, 0 < speedLimit L p M - ε ∧
        ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = ε • Wbar ∧ net (W (speedLimit L p M - ε)) = M ∧
          ∀ᵐ t ∂(volume.restrict (Ico 0 (speedLimit L p M - ε))), ∀ l,
            schatten p (Matrix.of (velocity W t l)) = 1) := by
  have hL0 : 0 < L := by omega
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [(isCompactSVD_svd M).rank_eq] at hw
  refine ⟨fun W hW => ?_, fun hcase => ?_⟩
  · filter_upwards [hW.2] with t ht l hne using steepest_norm_eq_one hp0 (ht l) hne
  · obtain ⟨Wbar, h1, ε₀, hε₀, h2⟩ := attaining_solution hL hp hM hw hcase
    refine ⟨Wbar, h1, ε₀, hε₀, fun ε hε => ?_⟩
    obtain ⟨hεT, W, h3, h4, h5⟩ := h2 ε hε
    have hT : 0 < speedLimit L p M - ε := sub_pos.2 hεT
    refine ⟨hT, W, h3, h4, h5, exact_speed_of_hit hL0 hp hM h3.1 (flow_iff_gflow.1 h3).hasUnitSpeed
      (fun l => ?_) hT.le h5⟩
    rw [h4]
    have h6 : schatten p (lay (ε • Wbar) l) = ε * schatten p (lay Wbar l) := schatten_smul hp0 hε.1.le (lay Wbar l)
    rw [h6]
    exact mul_le_of_le_one_right hε.1.le (h1 l)

end SchattenPDeepLinearCriticalExponents
