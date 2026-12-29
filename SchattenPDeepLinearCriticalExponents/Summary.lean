/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.AlmostEvery
public import SchattenPDeepLinearCriticalExponents.TheoremA

/-!
# The summary statement

For `L ≥ 2`, a target `M ≠ 0` and widths at least its rank, one theorem gives the time limit for
`1 < p < ∞`, says which of these exponents attain it, and states that at `p = 2 L` the product follows
the straight line to `M` from almost every start in the unit ball if `L = 2` or `M` has rank one, and
from a nonempty open set of starts in the unit ball in general.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Used to move the open set of Theorem B2 into the unit ball. -/
theorem basin_smul (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {w : Layers h}
    (hw : w ∈ basin p M) {a : ℝ} (ha : 0 < a) : a • w ∈ basin p M := by
  intro W hW hW0
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp)).ne'
  have h1 := (earlyFlow_iff_gflow.1 hW).rescale hL (coe_gt hp) ha
  rw [zero_mul] at h1
  have h2 := hw _ (earlyFlow_iff_gflow.2 h1) (by
    simp only [mul_zero]; rw [hW0, smul_smul, inv_mul_cancel₀ ha.ne', one_smul])
  simp only [align_smul hL hp0 M (inv_pos.2 ha)] at h2
  have h3 := h2.comp (tendsto_id.const_mul_atTop (inv_pos.2 ha))
  refine h3.congr fun t => ?_
  simp only [Function.comp, id]
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- **The summary statement.** Let `L ≥ 2`, `M ≠ 0`, and let all widths be at least the rank of `M`.
1. For `1 < p < ∞`, a path whose layers start with norm at most `ε` and move with speed at most one in the
   Schatten-`p` norm reaches `M` no earlier than `T_p^* - ε`.
2. For `1 < p < ∞`, steepest descent attains this limit from the best starts as `ε → 0+` if and only if
   `p = 2 L` or all nonzero singular values of `M` are equal.
3. At `p = 2 L`, if `L = 2` or `M` has rank one, the product follows the straight line to `M` from almost
   every start in the unit ball.
4. At `p = 2 L`, for every `L ≥ 2` and every rank, it does so for a nonempty open set of
   starts in the unit ball.
Parts 3 and 4 hold for every solution from such a start. -/
theorem schatten_time_optimal {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k) :
    (∀ p : ℝ≥0, 1 < p → ∀ ε : ℝ, 0 ≤ ε → ∀ W : ℝ → Layers h, IsPath W → HasUnitSpeed p W →
      (∀ l, schatten p (Matrix.of (W 0 l)) ≤ ε) →
        ∀ T : ℝ, 0 ≤ T → net (W T) = M → speedLimit L p M - ε ≤ T) ∧
    (∀ p : ℝ≥0, 1 < p → (attainmentRatio p M = 1 ↔
      p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j)) ∧
    (∀ p : ℝ≥0, p = 2 * L → (L = 2 ∨ M.rank = 1) →
      ∀ᵐ Wbar : Layers h, UnitStart p Wbar → FollowsLine p M Wbar) ∧
    (∀ p : ℝ≥0, p = 2 * L → ∃ O : Set (Layers h), IsOpen O ∧ O.Nonempty ∧
      ∀ Wbar ∈ O, UnitStart p Wbar ∧ FollowsLine p M Wbar) := by
  have hL0 : 0 < L := by omega
  refine ⟨fun p hp ε _ W hW hs h0 T hT hTM => (speed_limit hL M p (coe_gt hp) ε W hW hs h0).2.1 T hT hTM,
    fun p hp => (speed_limit_attained_iff hL M hM hw).2.1 p hp, fun p hp hcase => ?_, fun p hp => ?_⟩
  · filter_upwards [(straight_line_almost_every hL M hM hw hcase.symm p hp).2] with w h1 _ using h1.1
  · obtain ⟨hp1, -, -⟩ := two_L_facts hL hp
    have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp1)).ne'
    obtain ⟨h1, ⟨w, hwB⟩, -, h2⟩ := straight_line_on_basin hL (svdK_pos_of_ne hM) M _ _ _ (isCompactSVD_svd M)
      (fun k => by rw [← svdK_eq_rank]; exact hw k) p hp
    refine ⟨basin p M ∩ ⋂ l, {W : Layers h | schatten p (lay W l) < 1}, h1.inter (isOpen_iInter_of_finite fun l =>
      isOpen_lt (continuous_schatten_lay hp0 l) continuous_const), ?_, fun W hW => ⟨fun l => ?_, (h2 W hW.1).1⟩⟩
    · set c := ∑ l, schatten p (lay w l) with hc
      have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => schatten_nonneg _ _
      refine ⟨(c + 1)⁻¹ • w, basin_smul hL0 hp1 hwB (by positivity), mem_iInter.2 fun l => ?_⟩
      have h3 : schatten p (lay ((c + 1)⁻¹ • w) l) = (c + 1)⁻¹ * schatten p (lay w l) :=
        schatten_smul hp0 (by positivity) (lay w l)
      have h4 : schatten p (lay w l) ≤ c :=
        Finset.single_le_sum (f := fun l => schatten p (lay w l)) (fun _ _ => schatten_nonneg _ _) (Finset.mem_univ l)
      change schatten p (lay ((c + 1)⁻¹ • w) l) < 1
      rw [h3, inv_mul_lt_iff₀ (by linarith)]
      linarith
    · exact (mem_iInter.1 hW.2 l).le

end SchattenPDeepLinearCriticalExponents
