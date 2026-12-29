/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.EarlyUnique
public import SchattenPDeepLinearCriticalExponents.EarlyNegative
public import SchattenPDeepLinearCriticalExponents.EarlyMonotone

/-!
# Positive alignment from almost every start

Theorem C1, first statement, of the written proof (Lemma 6): for `L ≥ 2`, `1 < p < ∞`, `M ≠ 0` and
widths at least the rank of `M`, from almost every start the inner product `⟨M, P⟩` is positive from
some time on, along every solution of the early flow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

theorem frob_entryAffine (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    IsEntryAffine fun W : Layers h => frob M (net W) := by
  intro l i j W
  obtain ⟨S, x, y, h1⟩ := pre_setEntry W l i j (Fin.last L)
  refine ⟨frob M S, frob M (Matrix.vecMulVec x y), fun t => ?_⟩
  change frob M (pre (setEntry W l i j t) (Fin.last L)) = _
  rw [h1, frob_add_right, frob_smul_right]

theorem ae_ne_zero {F : Layers h → ℝ} (hF : Continuous F) (hA : IsEntryAffine F) (hne : ∃ W, F W ≠ 0) :
    ∀ᵐ W : Layers h, F W ≠ 0 := by
  have h1 : ∀ n : ℕ, ∀ᵐ W : Layers h, W ∈ Metric.closedBall (0 : Layers h) n → F W ≠ 0 := fun n => by
    have h2 := lintegral_npow_layers (β := 1 / 2) (by norm_num) (by norm_num) hF hA hne n
    have h3 := ae_lt_top ((continuous_npow (1 / 2)).comp hF).measurable h2
    rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet] at h3
    filter_upwards [h3] with W hW hWn h0
    have h4 := hW hWn
    simp only [Function.comp, h0, npow_zero (show (0 : ℝ) < 1 / 2 by norm_num)] at h4
    exact lt_irrefl _ h4
  filter_upwards [ae_all_iff.2 h1] with W hW
  obtain ⟨n, hn⟩ := exists_nat_ge ‖W‖
  exact hW n (by simpa using hn)

/-- `exists_good_solution` for finitely many functions at once. -/
theorem exists_good_family {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {ι : Type*}
    [Fintype ι] {F : ι → Layers h → ℝ} {β : ι → ℝ} (hβ : ∀ i, 0 < β i ∧ β i < 1) (hF : ∀ i, Continuous (F i))
    (hA : ∀ i, IsEntryAffine (F i)) (hne : ∀ i, ∃ W, F i W ≠ 0) :
    ∀ᵐ w : Layers h, ∀ N : ℕ, ∃ Y : ℝ → Layers h, GFlow p M 0 Y ∧ Y 0 = w ∧
      ∀ i, ∫⁻ t in Icc (0 : ℝ) N, npow (β i) (F i (Y t)) ≠ ∞ := by
  have hc : ∀ i, Continuous fun W => npow (β i) (F i W) := fun i => (continuous_npow _).comp (hF i)
  have h1 := exists_good_solution hp M (g := fun W => ∑ i, npow (β i) (F i W))
    (continuous_finsetSum _ fun i _ => hc i) (fun R => by
      rw [lintegral_finsetSum _ fun i _ => (hc i).measurable]
      exact ENNReal.sum_ne_top.2 fun i _ => lintegral_npow_layers (hβ i).1 (hβ i).2 (hF i) (hA i) (hne i) R)
  filter_upwards [h1] with w hw N
  obtain ⟨Y, hY, hY0, hY1⟩ := hw N
  refine ⟨Y, hY, hY0, fun i => ne_top_of_le_ne_top hY1 (lintegral_mono fun t => ?_)⟩
  exact Finset.single_le_sum (f := fun i => npow (β i) (F i (Y t))) (fun _ _ => zero_le) (Finset.mem_univ i)

theorem exists_aligned_frame (hL : 0 < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    ∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ, IsAlignedFrame U V Q ∧ IsSingularFrame M s Q := by
  obtain ⟨Q, h1, h2, h3⟩ := exists_singular_frame (h := h) hL hM (Function.Embedding.refl _) hw
  exact ⟨Q, ⟨h1.1, h2, h3⟩, h1⟩

theorem frob_frame_pos (hL : 0 < L) (hr : 0 < r) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s : Fin r → ℝ}
    (hs : ∀ i, 0 < s i) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q) :
    0 < frob M (net (diagLayers Q fun _ _ => 1)) := by
  rw [frob_net_diag hL hQ.1 hQ.2.2]
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  simpa using Finset.sum_pos (fun i _ => hs i) Finset.univ_nonempty

/-- The exponent for `unique_of_integrable`. -/
theorem exists_exponent {p : ℝ≥0} (hp : 1 < p) : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ 1 - 1 / ((p : ℝ) - 1) ≤ β := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2 : 0 < 1 / ((p : ℝ) - 1) := one_div_pos.2 (by linarith)
  exact ⟨max (1 / 2) (1 - 1 / ((p : ℝ) - 1)), lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith),
    le_max_right _ _⟩

theorem grad_ne_zero_of_frob {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : Layers h}
    (hf : frob M (net W) ≠ 0) (l : Fin L) : grad M W l ≠ 0 := fun h0 => hf (by
  rw [← frob_grad_lay M W l, h0, frob_zero_left])

theorem rate_pos_iff {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : Layers h} {l : Fin L}
    (hl : grad M W l ≠ 0) : 0 < rate p M 0 W := by
  rw [rate_zero]
  exact (dnorm_pos (coe_gt hp) hl).trans_le (Finset.single_le_sum (f := fun l => dnorm p (grad M W l))
    (fun _ _ => dnorm_nonneg _ _) (Finset.mem_univ l))

theorem GFlow.frob_sub {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : ℝ → Layers h}
    (hW : GFlow p M 0 W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, rate p M 0 (W t) = frob M (net (W b)) - frob M (net (W a)) := by
  have h1 := hW.pot_sub (coe_gt hp) ha hab
  rwa [pot_zero, pot_zero] at h1

/-- The first half of Lemma 6 of the written proof: such a time is excluded by `lintegral_half_top`. -/
theorem double_zero {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Y : ℝ → Layers h}
    (hY : GFlow p M 0 Y) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hf : frob M (net (Y t₀)) = 0) (hG : ∀ l, grad M (Y t₀) l = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 t₀, |frob M (net (Y t))| ≤ C * (t₀ - t) ^ 2 := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hS := hY.speed hp1
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn ((hS.continuousOn hp0).mono
    (show Icc 0 t₀ ⊆ Ici 0 from fun t ht => ht.1))).isBounded.exists_norm_le
  have hYR : ∀ t ∈ Icc 0 t₀, ‖Y t‖ ≤ R := fun t ht => hR _ (mem_image_of_mem _ ht)
  obtain ⟨K, hK, hlip⟩ := early_grad_lipschitz M R
  set B : Fin L → ℝ := fun l => √((h l.succ : ℝ) * h l.castSucc * h l.castSucc) with hB
  set C := (∑ l, B l) * (K * layBound h) with hC
  have hB0 : ∀ l, 0 ≤ B l := fun l => Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := mul_nonneg (Finset.sum_nonneg fun l _ => hB0 l) (mul_nonneg hK (layBound_nonneg h))
  have hrate : ∀ t ∈ Icc 0 t₀, rate p M 0 (Y t) ≤ C * (t₀ - t) := by
    intro t ht
    rw [rate_zero, hC, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    refine (dnorm_le_nF hp1 _).trans (mul_le_mul_of_nonneg_left ?_ (hB0 l))
    have h1 := hlip (Y t) (Y t₀) (hYR t ht) (hYR t₀ ⟨ht₀, le_rfl⟩) l
    rw [hG l, sub_zero, norm_sub_rev] at h1
    calc _ ≤ _ := h1
      _ ≤ K * (layBound h * (t₀ - t)) := mul_le_mul_of_nonneg_left (hS.norm_sub_le hp0 ht.1 ht.2) hK
      _ = _ := by ring
  refine ⟨C + 1, by linarith, fun t ht => ?_⟩
  have h1 := hY.frob_sub hp ht.1 ht.2
  rw [hf, zero_sub] at h1
  have h2 : ∫ τ in t..t₀, rate p M 0 (Y τ) ≤ ∫ _τ in t..t₀, C * (t₀ - t) :=
    intervalIntegral.integral_mono_on ht.2 (hS.intervalIntegrable_rate hp1 M 0 ht.1 ht₀) intervalIntegrable_const
      fun τ hτ => (hrate τ ⟨ht.1.trans hτ.1, hτ.2⟩).trans (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hC0)
  have h3 : 0 ≤ ∫ τ in t..t₀, rate p M 0 (Y τ) := intervalIntegral.integral_nonneg ht.2 fun τ _ => rate_nonneg _ _ _ _
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [h1] at h2 h3
  rw [abs_of_nonpos (by linarith)]
  nlinarith [sq_nonneg (t₀ - t)]

/-- **Theorem C1, positive alignment.** Let `L ≥ 2`, `1 < p < ∞`, `M ≠ 0`, and let all widths be at least
the rank of `M`. For almost every start, every solution of the early flow satisfies `⟨M, P⟩ > 0` from
some finite time on. -/
theorem early_alignment_positive {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k)
    (p : ℝ≥0) (hp : 1 < p) :
    ∀ᵐ Wbar : Layers h, ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → 0 < frob M (net (W t)) := by
  have hL0 : 0 < L := by omega
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hSVD := isCompactSVD_svd M
  have hr : 0 < svdK M := svdK_pos_of_ne hM
  have hw' : ∀ k, svdK M ≤ h k := fun k => by rw [← svdK_eq_rank]; exact hw k
  obtain ⟨Q, hQ, hQs⟩ := exists_aligned_frame (h := h) hL0 hSVD hw'
  obtain ⟨β, hβ, hβ1, hβe⟩ := exists_exponent hp
  obtain ⟨C, hC, hneg⟩ := early_negative_alignment_ends hL hr p hp
  have hfp := frob_frame_pos hL0 hr hSVD.2.2.2.1 hQs
  have hgood := exists_good_family hp M (ι := Option (Fin L)) (F := fun o => o.elim (fun W : Layers h => frob M (net W))
      fun l W => minor Q W l) (β := fun o => o.elim (1 / 2) fun _ => β)
    (by rintro (_ | l); exacts [⟨by norm_num, by norm_num⟩, ⟨hβ, hβ1⟩])
    (by rintro (_ | l); exacts [continuous_f M, continuous_minor Q l])
    (by rintro (_ | l); exacts [frob_entryAffine M, minor_entryAffine Q l])
    (by
      rintro (_ | l)
      · exact ⟨_, hfp.ne'⟩
      · exact ⟨diagLayers Q fun _ _ => 1, by
          change minor Q _ l ≠ 0
          rw [minor_frame hQ.1]; exact one_ne_zero⟩)
  filter_upwards [hgood, ae_ne_zero (continuous_f M) (frob_entryAffine M) ⟨_, hfp.ne'⟩] with w hw1 hw2 W hW hW0
  rw [earlyFlow_iff_gflow] at hW
  rcases lt_or_gt_of_ne hw2 with hlt | hgt
  swap
  · exact ⟨0, le_rfl, fun t ht => hW.frob_pos hp1 le_rfl ht (by rw [hW0]; exact hgt)⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|frob M (net w)| / sval M (svdK M - 1)) ^ (1 / (L : ℝ)))
  obtain ⟨Y, hY, hY0, hYi⟩ := hw1 N
  obtain ⟨t', ht'0, ht'1, ht'2⟩ := hneg h M _ _ _ hSVD Y (earlyFlow_iff_gflow.2 hY) (by rw [hY0]; exact hlt)
  have ht'N : t' ≤ N := ht'1.trans (by rw [hY0]; exact hN)
  have hYcI : ContinuousOn Y (Ici 0) := (hY.speed hp1).continuousOn hp0
  have hWcI : ContinuousOn W (Ici 0) := (hW.speed hp1).continuousOn hp0
  have hfY : ContinuousOn (fun t => frob M (net (Y t))) (Ici 0) := (continuous_f M).comp_continuousOn hYcI
  -- the first zero of `f` along `Y`
  obtain ⟨t₀, ht₀, hmin⟩ : ∃ t₀ ∈ Icc 0 t' ∩ (fun t => frob M (net (Y t))) ⁻¹' {0},
      ∀ t ∈ Icc 0 t' ∩ (fun t => frob M (net (Y t))) ⁻¹' {0}, t₀ ≤ t :=
    (isCompact_Icc.of_isClosed_subset ((hfY.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left).exists_isLeast ⟨t', ⟨ht'0, le_rfl⟩, ht'2⟩
  have hf0 : frob M (net (Y t₀)) = 0 := ht₀.2
  have ht₀0 : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀.1.1 fun h0 => ?_
    rw [← h0, hY0] at hf0
    exact hw2 hf0
  have hbefore : ∀ t ∈ Ico 0 t₀, frob M (net (Y t)) ≠ 0 := fun t ht h0 =>
    absurd (hmin t ⟨⟨ht.1, ht.2.le.trans ht₀.1.2⟩, h0⟩) (not_le.2 ht.2)
  have hsubN : ∀ T, T ≤ t₀ → Icc 0 T ⊆ Icc (0 : ℝ) N := fun T hT => Icc_subset_Icc_right (hT.trans (ht₀.1.2.trans ht'N))
  have heq : ∀ t ∈ Ico 0 t₀, W t = Y t := fun t ht =>
    unique_of_integrable hp hr hSVD hQ hβ hβe hY hW le_rfl ht.1 (by rw [hW0, hY0])
      (fun τ hτ l => grad_ne_zero_of_frob (hbefore τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩) l)
      (fun l => ne_top_of_le_ne_top (hYi (some l)) (lintegral_mono_set (hsubN t ht.2.le))) t ⟨ht.1, le_rfl⟩
  have heq0 : W t₀ = Y t₀ := by
    have h1 : Tendsto W (𝓝[Ico 0 t₀] t₀) (𝓝 (W t₀)) := (hWcI t₀ ht₀0.le).mono_left (nhdsWithin_mono _ fun t ht => ht.1)
    have h2 : Tendsto Y (𝓝[Ico 0 t₀] t₀) (𝓝 (Y t₀)) := (hYcI t₀ ht₀0.le).mono_left (nhdsWithin_mono _ fun t ht => ht.1)
    have : (𝓝[Ico 0 t₀] t₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀0.ne]
      exact ⟨ht₀0.le, le_rfl⟩
    exact tendsto_nhds_unique_of_eventuallyEq h1 h2 (eventually_nhdsWithin_of_forall heq)
  -- some gradient does not vanish there
  obtain ⟨l, hl⟩ : ∃ l, grad M (Y t₀) l ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨C', hC', h1⟩ := double_zero hp hY ht₀0.le hf0 hall
    exact ne_top_of_le_ne_top (hYi none) (lintegral_mono_set (hsubN t₀ le_rfl)) (lintegral_half_top ht₀0 hC' h1)
  refine ⟨t₀ + 1, by linarith, fun t ht => ?_⟩
  have h1 := hW.frob_sub hp ht₀0.le (show t₀ ≤ t by linarith)
  have h2 : 0 < ∫ τ in t₀..t, rate p M 0 (W τ) := by
    refine intervalIntegral.integral_pos (by linarith) (((hW.speed hp1).continuousOn_rate hp1 M 0).mono fun τ hτ =>
      ht₀0.le.trans hτ.1) (fun τ _ => rate_nonneg _ _ _ _) ⟨t₀, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [heq0]
    exact rate_pos_iff hp hl
  rw [h1, heq0, hf0] at h2
  linarith

end SchattenPDeepLinearCriticalExponents
