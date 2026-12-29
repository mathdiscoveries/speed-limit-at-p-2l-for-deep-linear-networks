/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.AlignmentPositive

/-!
# Uniqueness from almost every start

For `L ≥ 1`, `1 < p < ∞`, a target of rank at least two and widths at least the rank, the early flow
has only one solution on `[0, ∞)` from almost every start.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

/-- Used to restart solutions at a later time. -/
theorem GFlow.shift {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ} {W : ℝ → Layers h}
    (hW : GFlow p M c W) {a : ℝ} (ha : 0 ≤ a) : GFlow p M c fun t => W (a + t) := by
  refine Energy.gflow hp ⟨fun s t hs hst l => ?_, fun t ht => ?_⟩
  · have h1 := hW.speed hp (a + s) (a + t) (by linarith) (by linarith) l
    rwa [add_sub_add_left_eq_sub] at h1
  · have h1 := hW.pot_sub hp ha (show a ≤ a + t by linarith)
    have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := t) (fun s => rate p M c (W s)) a
    rw [add_zero] at h2
    simp only [add_zero]
    exact (h2.trans h1).le

/-- So the compressed determinant has a double zero in time where a gradient vanishes, and
`lintegral_half_top` excludes this. -/
theorem minor_le_sq (hr : 2 ≤ r) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsAlignedFrame U V Q)
    {R : ℝ} (hR : 0 < R) : ∃ C : ℝ, 0 < C ∧ ∀ (W : Layers h) (l : Fin L), nF (grad M W l) ≤ R →
      |minor Q W l| ≤ C * nF (grad M W l) ^ 2 := by
  have hs : 0 < ∏ i, s i := Finset.prod_pos fun i _ => hM.2.2.2.1 i
  refine ⟨R ^ (r - 2) / ∏ i, s i, by positivity, fun W l hW => ?_⟩
  have h1 := det_compress_le (hQ.1 l.succ) (hQ.1 l.castSucc) (grad M W l)
  rw [det_grad_frame hM hQ, abs_mul, abs_of_pos hs] at h1
  have h2 : ∏ i ∈ Finset.range r, sval (grad M W l) i ≤ R ^ (r - 2) * nF (grad M W l) ^ 2 := by
    calc ∏ i ∈ Finset.range r, sval (grad M W l) i ≤ ∏ _i ∈ Finset.range r, nF (grad M W l) :=
          Finset.prod_le_prod₀ (fun i _ => sval_nonneg _ _) fun i _ => sval_le_nF _ _
      _ = nF (grad M W l) ^ (r - 2) * nF (grad M W l) ^ 2 := by
          rw [Finset.prod_const, Finset.card_range, ← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nF_nonneg _) hW _) (sq_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  exact h1.trans h2

/-- **Uniqueness from almost every start.** This replaces the stratification of Section 4 of the written
proof. -/
theorem early_unique_ae (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (hr : 2 ≤ r) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    ∀ᵐ w : Layers h, ∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w → Y' 0 = w →
      ∀ t, 0 ≤ t → Y t = Y' t := by
  have hr0 : 0 < r := by omega
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨Q, hQ, -⟩ := exists_aligned_frame (h := h) hL hM hw
  obtain ⟨β, hβ, hβ1, hβe⟩ := exists_exponent hp
  have hne : ∀ l, ∃ W : Layers h, minor Q W l ≠ 0 := fun l =>
    ⟨diagLayers Q fun _ _ => 1, by rw [minor_frame hQ.1]; exact one_ne_zero⟩
  have hgood := exists_good_family hp M (ι := Fin L ⊕ Fin L) (F := fun o W => minor Q W (o.elim id id))
    (β := Sum.elim (fun _ => β) fun _ => 1 / 2)
    (by rintro (l | l); exacts [⟨hβ, hβ1⟩, ⟨by norm_num, by norm_num⟩])
    (fun o => continuous_minor Q _) (fun o => minor_entryAffine Q _) (fun o => hne _)
  filter_upwards [hgood, ae_all_iff.2 fun l => ae_ne_zero (continuous_minor Q l) (minor_entryAffine Q l) (hne l)]
    with w hw1 hw2
  have key : ∀ N : ℕ, ∃ Y : ℝ → Layers h, ∀ Y' : ℝ → Layers h, GFlow p M 0 Y' → Y' 0 = w → ∀ t ∈ Icc (0 : ℝ) N, Y' t = Y t := by
    intro N
    obtain ⟨Y, hY, hY0, hYi⟩ := hw1 N
    refine ⟨Y, fun Y' hY' hY'0 => ?_⟩
    have hS := hY.speed hp1
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn ((hS.continuousOn hp0).mono
      (show Icc 0 (N : ℝ) ⊆ Ici 0 from fun t ht => ht.1))).isBounded.exists_norm_le
    have hYR : ∀ t ∈ Icc (0 : ℝ) N, ‖Y t‖ ≤ R := fun t ht => hR _ (mem_image_of_mem _ ht)
    obtain ⟨K, hK, hlip⟩ := early_grad_lipschitz M R
    have hc0 := layBound_nonneg h
    have hgr : ∀ l, ∀ t₀ ∈ Icc (0 : ℝ) N, grad M (Y t₀) l = 0 → ∀ t ∈ Icc 0 t₀,
        nF (grad M (Y t) l) ≤ K * layBound h * (t₀ - t) := fun l t₀ ht₀ h0 t ht => by
      have h1 := hlip (Y t) (Y t₀) (hYR t ⟨ht.1, ht.2.trans ht₀.2⟩) (hYR t₀ ht₀) l
      rw [h0, sub_zero, norm_sub_rev] at h1
      calc _ ≤ _ := h1
        _ ≤ K * (layBound h * (t₀ - t)) := mul_le_mul_of_nonneg_left (hS.norm_sub_le hp0 ht.1 ht.2) hK
        _ = _ := by ring
    obtain ⟨C, hC, hmin⟩ := minor_le_sq hr hM hQ (R := K * layBound h * N + 1) (by positivity)
    refine unique_of_integrable hp hr0 hM hQ hβ hβe hY hY' le_rfl N.cast_nonneg (by rw [hY0, hY'0])
      (fun t₀ ht₀ l h0 => ?_) fun l => hYi (Sum.inl l)
    have hz : ∀ t ∈ Icc 0 t₀, |minor Q (Y t) l| ≤ C * (K * layBound h + 1) ^ 2 * (t₀ - t) ^ 2 := fun t ht => by
      have h1 := hgr l t₀ ht₀ h0 t ht
      have h3 : 0 ≤ t₀ - t := sub_nonneg.2 ht.2
      have h2 := hmin (Y t) l (h1.trans (by
        have := mul_le_mul_of_nonneg_left (show t₀ - t ≤ N by linarith [ht.1, ht₀.2]) (mul_nonneg hK hc0)
        linarith))
      refine h2.trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nF_nonneg _) (h1.trans ?_) 2) hC.le
      exact mul_le_mul_of_nonneg_right (by linarith) h3
    rcases ht₀.1.eq_or_lt with h2 | h2
    · have h3 := hz 0 ⟨le_rfl, ht₀.1⟩
      rw [← h2, sub_zero, hY0] at h3
      exact hw2 l (abs_nonpos_iff.1 (h3.trans (by norm_num)))
    · exact ne_top_of_le_ne_top (hYi (Sum.inr l)) (lintegral_mono_set (Icc_subset_Icc_right ht₀.2))
        (lintegral_half_top h2 (by positivity) hz)
  intro Y Y' hY hY' hY0 hY'0 t ht
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨Z, hZ⟩ := key N
  rw [hZ Y hY hY0 t ⟨ht, hN⟩, hZ Y' hY' hY'0 t ⟨ht, hN⟩]

end SchattenPDeepLinearCriticalExponents
