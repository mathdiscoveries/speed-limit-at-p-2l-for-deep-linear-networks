/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.ShadowNull
public import SchattenPDeepLinearCriticalExponents.UniqueAE
public import SchattenPDeepLinearCriticalExponents.Basin
public import SchattenPDeepLinearCriticalExponents.MaxStable

/-!
# Almost every start

The parts of Theorems B3 and C3 of the written proof about the limit from almost every start, for a
target of rank one at any depth `L ≥ 2`, or for `L = 2` and any positive rank. The widths are at least the
rank of the target, and `p > L` for the early flow or `p = 2 L` for the straight line.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

/-- The alternative at the start of the proof of Theorem C3: maximal alignment, or an approach to the
lower members of `K`. -/
theorem GFlow.max_or_low (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {g : ℝ}
    (hg : ∀ V ∈ criticalSet (h := h) p M, g < align p M V → align p M V = jmax L p M)
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hf : 0 < frob M (net (W t₁))) :
    Tendsto (fun t => align p M (W t)) atTop (𝓝 (jmax L p M)) ∨ Approaches (fun t => t⁻¹ • W t) (lowPart p M g) := by
  obtain ⟨j, hj, -⟩ := hW.exists_align_limit hL (coe_gt hp) ht₁ hf
  obtain ⟨φ, V, -, hV, hVj, -⟩ := hW.direction_limit hL (coe_gt hp) ht₁ hf hj (τ := fun n : ℕ => (n : ℝ))
    tendsto_natCast_atTop_atTop
  rcases lt_or_ge g j with h1 | h1
  · left
    rwa [← hg V hV (by rw [hVj]; exact h1), hVj]
  · right
    exact (hW.approaches hL (coe_gt hp) ht₁ hf hj).mono fun Z hZ => ⟨hZ.1, hZ.2.le.trans h1⟩

/-- **Theorem C3 for two layers**: from almost every start, the alignment tends to its maximum as `t → ∞`, along
every solution of the early flow. -/
theorem early_max_two {h : Fin (2 + 1) → ℕ} (hr : 2 ≤ r) {p : ℝ≥0} (hp : 2 < p)
    {M : Matrix (Fin (h (Fin.last 2))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last 2))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      Tendsto (fun t => align p M (W t)) atTop (𝓝 (jmax 2 p M)) := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  have hr0 : 0 < r := by omega
  obtain ⟨g, -, hg, hgap⟩ := exists_gap (h := h) le_rfl hp1 hr0 hM hw
  obtain ⟨e, he, hnull⟩ := shadow_null hr0 hp hM hw hg
  have h1 : ∀ n : ℕ, ∀ᵐ w : Layers h, 1 ≤ n → ((∀ Y Y' : ℝ → Layers h, GFlow p M 0 Y → GFlow p M 0 Y' → Y 0 = w →
      Y' 0 = w → Y n = Y' n) → ∀ Y : ℝ → Layers h, GFlow p M 0 Y → Y 0 = w → Y n ∉ shadow p M g e n) := fun n => by
    by_cases hn : 1 ≤ n
    · filter_upwards [pullback_null hp1 M (hnull n hn) n.cast_nonneg] with w hw _ using hw
    · exact Eventually.of_forall fun w h0 => absurd h0 hn
  filter_upwards [ae_all_iff.2 h1, early_unique_ae two_pos hp1 hr hM hw,
    early_alignment_positive le_rfl M (hM.ne_zero hr0) (fun k => hM.rank_eq.le.trans (hw k)) p hp1]
    with w hw1 hw2 hw3 W hW hW0
  obtain ⟨T, hT, hpos⟩ := hw3 W (earlyFlow_iff_gflow.2 hW) hW0
  refine (hW.max_or_low two_pos hp1 hgap hT (hpos T le_rfl)).resolve_right fun happ => ?_
  have h2 := happ (Metric.thickening e (lowPart p M g)) Metric.isOpen_thickening (Metric.self_subset_thickening he _)
  obtain ⟨T', hT'⟩ := eventually_atTop.1 h2
  obtain ⟨n, hn⟩ := exists_nat_ge (max T' 1)
  have hn1 : 1 ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  refine hw1 n hn1 (fun Y Y' hY hY' hY0 hY'0 => hw2 Y Y' hY hY' hY0 hY'0 n n.cast_nonneg) W hW hW0
    ⟨fun t => W (n + t), hW.shift (coe_gt hp1) n.cast_nonneg, by simp only [add_zero], fun t ht => ?_⟩
  exact Metric.thickening_subset_cthickening _ _ (hT' _ (by linarith [le_max_left T' (1 : ℝ)]))

/-- The part of the almost-everywhere statements that is common to Theorems B3 and C3. -/
theorem early_max_ae (hL : 2 ≤ L) (hr : 0 < r) {p : ℝ≥0} (hp : L < p) (hcase : r = 1 ∨ L = 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      Tendsto (fun t => align p M (W t)) atTop (𝓝 (jmax L p M)) ∧
        Approaches (fun t => t⁻¹ • W t) {V | V ∈ criticalSet p M ∧ align p M V = jmax L p M} := by
  have hL0 : 0 < L := by omega
  have hp1 : 1 < p := lt_trans (by exact_mod_cast hL) hp
  have hpos := early_alignment_positive hL M (hM.ne_zero hr) (fun k => hM.rank_eq.le.trans (hw k)) p hp1
  suffices H : ∀ᵐ w : Layers h, ∀ W : ℝ → Layers h, GFlow p M 0 W → W 0 = w →
      Tendsto (fun t => align p M (W t)) atTop (𝓝 (jmax L p M)) by
    filter_upwards [H, hpos] with w h1 h2 W hW hW0
    obtain ⟨T, hT, h3⟩ := h2 W (earlyFlow_iff_gflow.2 hW) hW0
    exact ⟨h1 W hW hW0, hW.approaches hL0 (coe_gt hp1) hT (h3 T le_rfl) (h1 W hW hW0)⟩
  by_cases h1r : r = 1
  · subst h1r
    filter_upwards [hpos] with w h2 W hW hW0
    obtain ⟨T, hT, h3⟩ := h2 W (earlyFlow_iff_gflow.2 hW) hW0
    obtain ⟨j, hj, -⟩ := hW.exists_align_limit hL0 (coe_gt hp1) hT (h3 T le_rfl)
    obtain ⟨φ, Z, -, hZ, hZj, -⟩ := hW.direction_limit hL0 (coe_gt hp1) hT (h3 T le_rfl) hj (τ := fun n : ℕ => (n : ℝ))
      tendsto_natCast_atTop_atTop
    rwa [← align_eq_of_rank_one hL0 hp1 hp hM hZ, hZj]
  · obtain rfl : L = 2 := hcase.resolve_left h1r
    exact early_max_two (by omega) (by exact_mod_cast hp) hM hw

/-- **Theorem C3, almost every start.** Let `p > L ≥ 2`, let all widths be at least `r = rank M ≥ 1`, and
let `M` have rank one or let `L = 2`. For almost every start, along every solution of the early flow,
`W(t) / t` approaches the maximising part of `K`, and `P / ‖P‖_F` tends to `N / ‖N‖_F`, where `N = U
diag(s_i ^ (L/(p-L))) Vᵀ` has rank `r`. -/
theorem early_full_rank_almost_every {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : L < p) (hcase : r = 1 ∨ L = 2) (N : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (hN : N = U * Matrix.diagonal (fun i => s i ^ ((L : ℝ) / (p - L))) * Vᵀ) :
    N.rank = r ∧ ∀ᵐ Wbar : Layers h, ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      Approaches (fun t => t⁻¹ • W t) (maxCriticalSet p M) ∧
      Tendsto (fun t => (schatten 2 (net (W t)))⁻¹ • net (W t)) atTop (𝓝 ((schatten 2 N)⁻¹ • N)) := by
  have hL0 : 0 < L := by omega
  have hp1 : 1 < p := lt_trans (by exact_mod_cast hL) hp
  refine ⟨by rw [hN]; exact rank_dec hM.1 hM.2.1 fun i => (Real.rpow_pos_of_pos (hM.2.2.2.1 i) _).ne', ?_⟩
  filter_upwards [early_max_ae hL hr hp hcase hM hw] with w h1 W hW hW0
  have h2 := (h1 W (earlyFlow_iff_gflow.1 hW) hW0).2
  rw [← maxCriticalSet_eq hL hp1 hr hM hw] at h2
  exact ⟨h2, (((maximiser_products hL hr M U s V hM hw p hp1).1 hp N hN).2 W hW).2 h2⟩

/-- **Theorem B3, almost every start.** Let `L ≥ 2` and `p = 2 L`, and let all widths be at least `rank M
≥ 1`. If `M` has rank one, or if `L = 2`, then almost every `W̄` lies in `B_{2L}`. So from almost every
`W̄`, and along every choice of solutions, the product and the loss follow the straight line. -/
theorem straight_line_almost_every {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k)
    (hcase : M.rank = 1 ∨ L = 2) (p : ℝ≥0) (hp : p = 2 * L) :
    (∀ᵐ Wbar : Layers h, Wbar ∈ basin p M) ∧
    ∀ᵐ Wbar : Layers h, FollowsLine p M Wbar ∧ LossFollowsLine p M Wbar := by
  obtain ⟨hp1, hpL, -⟩ := two_L_facts hL hp
  have hSVD := isCompactSVD_svd M
  have hr : 0 < svdK M := svdK_pos_of_ne hM
  have hcase' : svdK M = 1 ∨ L = 2 := by rwa [svdK_eq_rank] at hcase
  have h1 : ∀ᵐ Wbar : Layers h, Wbar ∈ basin p M := by
    filter_upwards [early_max_ae hL hr hpL hcase' hSVD fun k => by rw [← svdK_eq_rank]; exact hw k] with w h2 W hW hW0
    have h3 := (h2 W (earlyFlow_iff_gflow.1 hW) hW0).1
    rwa [jmax, ite_eq_left hpL] at h3
  refine ⟨h1, ?_⟩
  filter_upwards [h1] with w hw
  have h2 := followsLine_of_mem_basin hL hM hp hw
  exact ⟨h2, h2.loss hM⟩

end SchattenPDeepLinearCriticalExponents
