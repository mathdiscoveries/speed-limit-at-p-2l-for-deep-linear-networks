/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Main
public import SchattenPDeepLinearCriticalExponents.ScalarExample
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sanity tests

1. For each compared theorem, objects that satisfy its hypotheses.
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

The networks have two layers. The target is `diag(2, 1)` with all widths `2`, or the `1 × 1` matrix `1`
with all widths `1`; the second one is used wherever a solution of the flow is needed. The solutions of the
scalar network come from `Scalar.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenPDeepLinearCriticalExponents

namespace Sanity

/-! ## Hypotheses of the compared theorems -/

theorem schatten_time_optimal_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, M.rank ≤ h k), True :=
  ⟨2, le_rfl, twos, diagTarget, diagTarget_ne_zero, diagTarget_rank_le, trivial⟩

theorem speed_limit_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (p : ℝ≥0∞) (_ : 1 < p) (ε : ℝ) (W : ℝ → Layers h) (_ : IsPath W) (_ : HasUnitSpeed p W)
      (_ : ∀ l, schatten p (Matrix.of (W 0 l)) ≤ ε), True := by
  have hp : (∞ : ℝ≥0∞) ≠ 0 := ENNReal.top_ne_zero
  have hF := flow_pair hp (a := 1 / 2) (by norm_num)
  refine ⟨2, le_rfl, ones, unitTarget, ∞, ENNReal.one_lt_top, 1 / 2, _, hF.1, ?_, fun l => ?_, trivial⟩
  · filter_upwards [hF.2] with t ht l using (ht l).1
  · rw [schatten_layer hp]
    fin_cases l <;> norm_num [pair]

theorem speed_limit_attained_iff_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, M.rank ≤ h k), True :=
  schatten_time_optimal_nonvacuous

theorem speed_limit_attained_from_fixed_start_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, M.rank ≤ h k), True :=
  schatten_time_optimal_nonvacuous

theorem trace_norm_attains_speed_limit_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, M.rank ≤ h k), True :=
  schatten_time_optimal_nonvacuous

theorem attained_at_exact_unit_speed_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, M.rank ≤ h k) (p : ℝ≥0∞) (_ : 1 ≤ p), True :=
  ⟨2, le_rfl, twos, diagTarget, diagTarget_ne_zero, diagTarget_rank_le, 1, le_rfl, trivial⟩

theorem steepest_direction_unique_nonvacuous :
    ∃ (m n k : ℕ) (_ : 0 < k) (p : ℝ≥0) (_ : 1 < p) (A : Matrix (Fin m) (Fin k) ℝ) (g : Fin k → ℝ)
      (B : Matrix (Fin n) (Fin k) ℝ) (_ : Aᵀ * A = 1) (_ : Bᵀ * B = 1) (_ : ∀ i, 0 < g i)
      (_ : Matrix (Fin m) (Fin n) ℝ), True :=
  ⟨2, 2, 2, two_pos, 3, by norm_num, 1, ![2, 1], 1, by simp, by simp, diagTarget_svd.2.2.2.1, 0, trivial⟩

theorem solutions_exist_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (p : ℝ≥0∞) (_ : 1 < p) (_ : Layers h), True :=
  ⟨2, le_rfl, twos, diagTarget, ∞, ENNReal.one_lt_top, 0, trivial⟩

theorem early_flow_is_limit_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (p : ℝ≥0) (_ : 1 < p) (Wbar : Layers h) (ε : ℕ → ℝ) (W : ℕ → ℝ → Layers h)
      (_ : ∀ n, 0 < ε n) (_ : Tendsto ε atTop (𝓝 0)) (_ : ∀ n, Flow p M (W n) ∧ W n 0 = ε n • Wbar),
      True := by
  have h0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
  refine ⟨2, le_rfl, ones, unitTarget, 4, by norm_num, pair 1 1, fun n => 1 / ((n : ℝ) + 1),
    fun n t => pair (min (1 / ((n : ℝ) + 1) + t) 1) (min (1 / ((n : ℝ) + 1) + t) 1), h0,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun n => ⟨flow_pair (by simp) (h0 n).le, ?_⟩, trivial⟩
  rw [smul_pair, mul_one]
  dsimp only
  rw [add_zero, min_eq_left (h1 n)]

theorem aligned_solution_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V)
      (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (_ : IsAlignedFrame U V Q)
      (p : ℝ≥0) (_ : 1 < p) (w : Fin r → ℝ) (_ : ∀ i, 0 < w i) (ε : ℝ) (_ : 0 < ε)
      (_ : ∀ i, (ε * w i) ^ L < s i), True := by
  refine ⟨2, le_rfl, twos, 2, two_pos, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => 1, twos_frame,
    3, by norm_num, fun _ => 1, fun _ => one_pos, 1 / 2, by norm_num, fun i => ?_, trivial⟩
  fin_cases i <;> norm_num

theorem certificate_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (p : ℝ≥0) (_ : p = 2 * L) (W : ℝ → Layers h) (_ : Flow p M W) (t₀ : ℝ) (_ : 0 ≤ t₀)
      (_ : ∀ l, W t₀ l ≠ 0), True := by
  refine ⟨2, le_rfl, ones, unitTarget, fun H => ?_, 2 * (2 : ℕ), rfl, _,
    flow_pair (by simp) (a := 1 / 2) (by norm_num), 0, le_rfl, fun l H => ?_, trivial⟩
  · have := congrFun (congrFun H 0) 0
    rw [unitTarget_apply] at this
    exact one_ne_zero this
  · have := congrFun (congrFun H 0) 0
    fin_cases l <;> norm_num [pair] at this

theorem straight_line_on_basin_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V) (_ : ∀ k, r ≤ h k)
      (p : ℝ≥0) (_ : p = 2 * L), True :=
  ⟨2, le_rfl, twos, 2, two_pos, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => le_rfl, 2 * (2 : ℕ),
    rfl, trivial⟩

theorem straight_line_almost_every_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, M.rank ≤ h k) (_ : M.rank = 1 ∨ L = 2) (p : ℝ≥0) (_ : p = 2 * L), True :=
  ⟨2, le_rfl, twos, diagTarget, diagTarget_ne_zero, diagTarget_rank_le, Or.inr rfl, 2 * (2 : ℕ), rfl,
    trivial⟩

theorem exact_rate_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 2 ≤ r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V)
      (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (_ : IsAlignedFrame U V Q)
      (p : ℝ≥0) (_ : p = 2 * L) (w : Fin r → ℝ) (_ : ∀ i, 0 < w i), True :=
  ⟨2, le_rfl, twos, 2, le_rfl, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => 1, twos_frame,
    2 * (2 : ℕ), rfl, fun _ => 1, fun _ => one_pos, trivial⟩

theorem unique_before_completion_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V)
      (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (_ : IsAlignedFrame U V Q)
      (p : ℝ≥0) (_ : p = 2 * L) (w : Fin r → ℝ) (_ : ∀ i, 0 < w i) (ε : ℝ) (_ : 0 < ε)
      (_ : ∀ i, (ε * w i) ^ L < s i) (u : ℝ → Fin r → ℝ) (W : ℝ → Layers h)
      (_ : IsAlignedSolution p M Q ε w u) (_ : Flow p M W) (_ : W 0 = ε • diagLayers Q (fun _ => w))
      (T : ℝ) (_ : ∀ t ∈ Ico 0 T, ∀ i, modeFraction L s (u t) i < 1) (t : ℝ) (_ : t ∈ Icc 0 T), True := by
  have hF : Flow ((2 * (2 : ℕ) : ℝ≥0) : ℝ≥0∞) unitTarget _ :=
    flow_pair (by simp) (a := 1 / 2) (by norm_num)
  refine ⟨2, le_rfl, ones, 1, one_pos, unitTarget, 1, fun _ => 1, 1, unitTarget_svd, fun _ => 1,
    ones_frame, 2 * (2 : ℕ), rfl, fun _ => 1, fun _ => one_pos, 1 / 2, by norm_num, fun _ => by norm_num,
    fun t _ => min (1 / 2 + t) 1, _, ⟨?_, ?_⟩, hF, ?_, 1 / 4, fun t ht i => ?_, 0, by norm_num, trivial⟩
  · simpa only [diagLayers_ones] using hF
  · funext i
    norm_num
  · rw [diagLayers_ones, smul_pair]
    norm_num
  · have h1 : min (1 / 2 + t) 1 < 1 := (min_le_left _ _).trans_lt (by linarith [ht.2])
    simpa [modeFraction] using h1

theorem early_alignment_positive_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, M.rank ≤ h k) (p : ℝ≥0) (_ : 1 < p), True :=
  ⟨2, le_rfl, twos, diagTarget, diagTarget_ne_zero, diagTarget_rank_le, 3, by norm_num, trivial⟩

theorem early_negative_alignment_ends_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (r : ℕ) (_ : 0 < r) (p : ℝ≥0) (_ : 1 < p), True :=
  ⟨2, le_rfl, 2, two_pos, 3, by norm_num, trivial⟩

theorem early_alignment_monotone_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (p : ℝ≥0) (_ : 1 < p), True :=
  ⟨2, le_rfl, twos, diagTarget, 3, by norm_num, trivial⟩

theorem critical_set_description_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V) (_ : ∀ k, r ≤ h k)
      (p : ℝ≥0) (_ : 1 < p) (_ : p ≠ L), True :=
  ⟨2, le_rfl, twos, 2, two_pos, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => le_rfl, 3,
    by norm_num, by norm_num, trivial⟩

theorem critical_set_description_at_depth_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V) (_ : ∀ k, r ≤ h k)
      (p : ℝ≥0) (_ : p = L), True :=
  ⟨2, le_rfl, twos, 2, two_pos, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => le_rfl, (2 : ℕ), rfl,
    trivial⟩

theorem alignment_maximum_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V) (_ : ∀ k, r ≤ h k)
      (p : ℝ≥0) (_ : 1 < p), True :=
  ⟨2, le_rfl, twos, 2, two_pos, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => le_rfl, 3,
    by norm_num, trivial⟩

theorem critical_set_stability_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V) (_ : ∀ k, r ≤ h k)
      (p : ℝ≥0) (_ : 1 < p), True :=
  alignment_maximum_nonvacuous

theorem maximiser_products_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V) (_ : ∀ k, r ≤ h k)
      (p : ℝ≥0) (_ : 1 < p), True :=
  alignment_maximum_nonvacuous

theorem early_full_rank_almost_every_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V) (_ : ∀ k, r ≤ h k)
      (p : ℝ≥0) (_ : L < p) (_ : r = 1 ∨ L = 2) (N : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : N = U * Matrix.diagonal (fun i => s i ^ ((L : ℝ) / (p - L))) * Vᵀ), True :=
  ⟨2, le_rfl, twos, 2, two_pos, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => le_rfl, 3,
    by norm_num, Or.inr rfl, _, rfl, trivial⟩

theorem modes_complete_in_order_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V)
      (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (_ : IsAlignedFrame U V Q)
      (p : ℝ≥0) (_ : L < p) (w : Fin r → ℝ) (_ : ∀ i, 0 < w i), True :=
  ⟨2, le_rfl, twos, 2, two_pos, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => 1, twos_frame, 3,
    by norm_num, fun _ => 1, fun _ => one_pos, trivial⟩

theorem modes_one_at_a_time_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V)
      (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (_ : IsAlignedFrame U V Q)
      (p : ℝ≥0) (_ : 1 < p) (w : Fin r → ℝ) (_ : ∀ i, 0 < w i) (j : Fin r)
      (_ : (p < L ∧ ∀ i, i ≠ j →
          s j ^ (-(1 / ((p : ℝ) - 1))) * w j ^ (-((L - (p : ℝ)) / (p - 1))) <
            s i ^ (-(1 / ((p : ℝ) - 1))) * w i ^ (-((L - (p : ℝ)) / (p - 1)))) ∨
        (p = L ∧ ∀ i, i ≠ j → s i < s j))
      (θ : ℝ) (_ : θ ∈ Ioo (0 : ℝ) 1) (η : ℝ) (_ : η > 0), True := by
  refine ⟨2, le_rfl, twos, 2, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => 1, twos_frame, (2 : ℕ),
    by norm_num, fun _ => 1, fun _ => one_pos, 0, Or.inr ⟨rfl, fun i hi => ?_⟩, 1 / 2, by norm_num, 1,
    one_pos, trivial⟩
  fin_cases i
  · exact absurd rfl hi
  · norm_num

theorem modes_diagonal_starts_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 0 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V)
      (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (_ : IsAlignedFrame U V Q)
      (p : ℝ≥0) (_ : 1 < p) (_ : p < L) (_ : Fin r), True := by
  refine ⟨2, le_rfl, twos, 2, two_pos, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => 1, twos_frame,
    3 / 2, ?_, ?_, 1, trivial⟩
  · rw [← NNReal.coe_lt_coe]
    norm_num
  · rw [← NNReal.coe_lt_coe]
    norm_num

theorem modes_rank_one_family_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (hr : 1 < r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V)
      (_ : s ⟨1, hr⟩ < s ⟨0, Nat.zero_lt_of_lt hr⟩) (p : ℝ≥0) (_ : 1 < p)
      (e : (k : Fin (L + 1)) → Fin (h k) → ℝ) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → e k ⬝ᵥ e k = 1)
      (ξ₀ η₀ β₀ : ℝ) (_ : 0 < ξ₀) (_ : 0 < η₀) (_ : 0 < β₀)
      (form : ℝ → ℝ → ℝ → Layers h)
      (_ : form = twoModeLayers (fun i => U i ⟨1, hr⟩) (fun i => U i ⟨0, Nat.zero_lt_of_lt hr⟩)
        (fun i => V i ⟨1, hr⟩) (fun i => V i ⟨0, Nat.zero_lt_of_lt hr⟩) e)
      (a : ℝ) (_ : a = s ⟨0, Nat.zero_lt_of_lt hr⟩ / s ⟨1, hr⟩), True := by
  refine ⟨2, le_rfl, twos, 2, one_lt_two, diagTarget, 1, ![2, 1], 1, diagTarget_svd, ?_, 3, by norm_num,
    fun _ => ![1, 0], fun _ _ _ => ?_, 1, 1, 1, one_pos, one_pos, one_pos, _, rfl, _, rfl, trivial⟩
  · norm_num
  · simp [dotProduct, Fin.sum_univ_two]

/-! ## Matrices -/

theorem frob_holds : frob !![1, 2; 3, 4] !![1, 0; 0, 1] = 5 := by
  rw [frob_eq_sum]
  simp [Fin.sum_univ_two]
  norm_num

theorem frob_fails : frob !![1, 2; 3, 4] !![1, 0; 0, 1] ≠ 10 := by
  rw [frob_holds]
  norm_num

theorem sval_holds : sval !![-3] 0 = 3 := by
  rw [sval_one]
  simp

theorem sval_fails : sval !![-3] 0 ≠ -3 := by
  rw [sval_holds]
  norm_num

theorem schatten_two_holds : schatten 2 !![3, 4] = 5 := by
  rw [schatten_two, frob_eq_sum, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

theorem schatten_top_holds : schatten ∞ !![-3] = 3 := by
  rw [schatten_one ENNReal.top_ne_zero]
  simp

theorem schatten_fails : schatten 2 !![3, 4] ≠ 7 := by
  rw [schatten_two_holds]
  norm_num

theorem isCompactSVD_holds : IsCompactSVD (Matrix.diagonal ![2, 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 1]
    (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  diagTarget_svd

theorem isCompactSVD_fails : ¬ IsCompactSVD (Matrix.diagonal ![2, 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ![1, 1] (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun H => by
  have := congrFun (congrFun H.2.2.2.2 0) 0
  simp at this

/-! ## Networks and their training -/

theorem layers_holds : Subsingleton (Layers (L := 2) fun _ => 0) :=
  ⟨fun _ _ => funext fun _ => funext fun i => Fin.elim0 i⟩

theorem layers_fails : ¬ Subsingleton (Layers ones) := fun H => by
  have := H.elim (pair 0 0) (pair 1 1)
  rw [pair_inj] at this
  exact zero_ne_one this.1

theorem net_holds : net (pair 2 3) = (6 : ℝ) • unitTarget := by
  rw [net_pair]
  norm_num

theorem net_fails : net (pair 2 3) ≠ (5 : ℝ) • unitTarget := fun H => by
  have := congrFun (congrFun H 0) 0
  rw [net_apply, Matrix.smul_apply, unitTarget_apply, pair_zero, pair_one] at this
  norm_num at this

theorem loss_holds : loss unitTarget (pair 1 3) = 2 := by
  rw [loss_ones, pair_zero, pair_one]
  norm_num

theorem loss_fails : loss unitTarget (pair 1 3) ≠ 0 := by
  rw [loss_holds]
  norm_num

theorem layerPairing_holds : layerPairing ((1 : ℝ) • unitTarget) (pair 2 3) 0 (fun _ _ => 5) = 15 := by
  rw [layerPairing_zero, pair_one]
  norm_num

theorem layerPairing_fails : layerPairing ((1 : ℝ) • unitTarget) (pair 2 3) 0 (fun _ _ => 5) ≠ 10 := by
  rw [layerPairing_holds]
  norm_num

theorem isSteepest_holds : IsSteepest 4 unitTarget (pair 1 1) 0 (pair 1 1 0) :=
  (critical_ones (by norm_num) 0).2

theorem isSteepest_fails : ¬ IsSteepest 4 unitTarget (pair 1 1) 0 (pair 0 0 0) := fun H => by
  rw [← one_smul ℝ unitTarget, scalar_isSteepest_iff (by norm_num)] at H
  have := steepest_eq_one one_pos one_pos H.1 H.2
  rw [pair_zero] at this
  exact zero_ne_one this

theorem isPath_holds : IsPath (fun t => pair (1 + t) (2 + t)) :=
  (earlyFlow_pair (p := 4) (by norm_num) one_pos two_pos).1

theorem isPath_fails : ¬ IsPath (fun t => pair (if t ≤ 1 then 0 else 1) 0) := fun H => by
  have hc := (H.entry 0 0 0).continuousOn le_rfl (zero_le_two (α := ℝ))
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_two (α := ℝ)) hc
    (show (1 / 2 : ℝ) ∈ Icc _ _ by simp only [pair_zero]; norm_num)
  simp only [pair_zero] at ht
  split_ifs at ht <;> norm_num at ht

theorem velocity_holds : velocity (fun t => pair (3 * t) 0) 0 = pair 3 0 := by
  rw [velocity_pair (fun t => 3 * t) (fun _ => 0), pair_inj]
  constructor
  · simp
  · simp

theorem velocity_fails : velocity (fun t => pair (3 * t) 0) 0 ≠ pair 0 0 := by
  rw [velocity_holds, Ne, pair_inj]
  norm_num

theorem hasUnitSpeed_holds : HasUnitSpeed 4 (fun t => pair (1 + t) (2 + t)) := by
  filter_upwards [(earlyFlow_pair (p := 4) (by norm_num) one_pos two_pos).2] with t ht l using (ht l).1

theorem hasUnitSpeed_fails : ¬ HasUnitSpeed 4 (fun t => pair (3 * t) 0) := fun H => by
  obtain ⟨t, ht⟩ := exists_time H
  have h1 := ht 0
  rw [schatten_layer (by norm_num), velocity_pair (fun t => 3 * t) (fun _ => 0), pair_zero] at h1
  have h2 : deriv (fun t : ℝ => 3 * t) t = 3 := by simp
  rw [h2] at h1
  norm_num at h1

theorem flow_holds : Flow 4 unitTarget (fun t => pair (min (1 / 2 + t) 1) (min (1 / 2 + t) 1)) :=
  flow_pair (by norm_num) (by norm_num)

theorem flow_fails : ¬ Flow 4 unitTarget (fun _ => pair (1 / 2) (1 / 2)) := fun H => by
  have := flow_product (by norm_num) H (by norm_num) (by norm_num) rfl zero_le_one
  rw [pair_zero, pair_one] at this
  norm_num at this

theorem earlyFlow_holds : EarlyFlow 4 unitTarget (fun t => pair (1 + t) (2 + t)) :=
  earlyFlow_pair (by norm_num) one_pos two_pos

theorem earlyFlow_fails : ¬ EarlyFlow 4 unitTarget (fun _ => pair 1 1) := fun H => by
  have := earlyFlow_unique (by norm_num) H one_pos one_pos rfl zero_le_one
  rw [pair_inj] at this
  norm_num at this

/-! ## The speed limit -/

theorem unitStart_holds : UnitStart 4 (pair 1 (-1)) := fun l => by
  rw [schatten_layer (by norm_num)]
  fin_cases l <;> simp [pair]

theorem unitStart_fails : ¬ UnitStart 4 (pair 2 0) := fun H => by
  have := H 0
  rw [schatten_layer (by norm_num), pair_zero] at this
  norm_num at this

theorem speedLimit_holds : speedLimit 2 4 !![9] = 3 := by
  rw [speedLimit_entry (by simp), Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

theorem speedLimit_fails : speedLimit 2 4 !![9] ≠ 9 := by
  rw [speedLimit_holds]
  norm_num

theorem hittingTime_holds : hittingTime 4 unitTarget (1 / 2) 0 (pair 1 1) = ENNReal.ofReal (1 / 2) :=
  hittingTime_half (by norm_num)

theorem hittingTime_fails : hittingTime 4 unitTarget (1 / 2) 0 (pair 1 1) ≠ 0 := by
  rw [hittingTime_holds, Ne, ENNReal.ofReal_eq_zero]
  norm_num

theorem attainmentRatio_holds : attainmentRatio 4 unitTarget = 1 :=
  attainmentRatio_ones (by norm_num) (by simp)

theorem attainmentRatio_fails : attainmentRatio 4 unitTarget ≠ 2 := by
  rw [attainmentRatio_holds]
  norm_num

theorem startRatio_holds : startRatio 4 unitTarget (pair 1 1) = 1 := by
  have h0 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2 : (4 : ℝ≥0∞) / 2 ≠ 0 := by simp
  have hS : speedLimit 2 4 unitTarget = 1 := by rw [speedLimit_entry h2]; simp
  have hU : UnitStart 4 (pair 1 1) := fun l => by
    rw [schatten_layer h0]
    fin_cases l <;> simp [pair]
  refine le_antisymm (startRatio_le ⟨1, one_pos, fun ε hε => ⟨hS ▸ hε.2, _, flow_pair h0 hε.1.le, ?_, ?_⟩⟩)
    (attainmentRatio_holds.symm.trans_le (ratio_le_startRatio 4 unitTarget hU))
  · simp only [add_zero, min_eq_left hε.2.le]
    rw [smul_pair, mul_one]
  · simp only [hS, add_sub_cancel, min_self]
    rw [net_pair]; simp

theorem startRatio_fails : startRatio 4 unitTarget (pair 1 1) ≠ 2 := by
  rw [startRatio_holds]
  norm_num

/-! ## The straight line to the target -/

theorem lineDist_holds : lineDist unitTarget (fun t => pair t t) (1 / 2) = 0 := by
  rw [lineDist_ones, pair_zero, pair_one]
  norm_num

theorem lineDist_fails : lineDist unitTarget (fun _ => pair 0 0) 1 ≠ 0 := by
  rw [lineDist_ones, pair_zero, pair_one]
  norm_num

theorem followsLine_holds : FollowsLine 4 unitTarget (pair 1 1) := followsLine_ones (by norm_num)

theorem followsLine_fails : ¬ FollowsLine 4 unitTarget (pair 0 0) := fun H => by
  obtain ⟨ε₀, h0, H⟩ := H (1 / 2) (by norm_num)
  have := H (ε₀ / 2) ⟨half_pos h0, half_lt_self h0⟩ _ (flow_zero (by norm_num))
    (by rw [smul_pair, mul_zero]) 1 zero_le_one
  rw [lineDist_ones, pair_zero, pair_one] at this
  norm_num at this

theorem lossFollowsLine_holds : LossFollowsLine 4 unitTarget (pair 1 1) :=
  lossFollowsLine_ones (by norm_num)

theorem lossFollowsLine_fails : ¬ LossFollowsLine 4 unitTarget (pair 0 0) := fun H => by
  obtain ⟨ε₀, h0, H⟩ := H (1 / 4) (by norm_num)
  have := H (ε₀ / 2) ⟨half_pos h0, half_lt_self h0⟩ _ (flow_zero (by norm_num))
    (by rw [smul_pair, mul_zero]) 1 zero_le_one
  rw [loss_ones, norm_unitTarget two_ne_zero, pair_zero, pair_one] at this
  norm_num at this

/-! ## Alignment -/

theorem align_holds : align 4 unitTarget (pair 2 3) = 1 := align_ones_pos (by norm_num) two_pos three_pos

theorem align_fails : align 4 unitTarget (pair 2 3) ≠ 6 := by
  rw [align_holds]
  norm_num

theorem alignMax_holds : alignMax 2 4 (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := alignMax_ones 4

theorem alignMax_fails : alignMax 2 4 (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
  rw [alignMax_holds]
  norm_num

theorem basin_holds : pair 1 1 ∈ basin 4 unitTarget := fun W hW h0 => by
  have h4 : ((4 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have h3 : alignMax 2 4 unitTarget = 1 := alignMax_ones 4
  rw [h3]
  refine (tendsto_congr' ?_).2 tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [earlyFlow_unique h4 hW one_pos one_pos h0 ht]
  exact align_ones_pos h4 (by positivity) (by positivity)

theorem basin_fails : ¬ pair 0 0 ∈ basin 4 unitTarget := fun H => by
  have h4 : ((4 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have h1 := H _ (earlyFlow_zero h4) rfl
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  have h3 : alignMax 2 4 unitTarget = 1 := alignMax_ones 4
  rw [h3, align_ones h4, pair_zero, pair_one] at h2
  norm_num at h2

theorem growthBound_holds : growthBound 4 (fun _ => pair 1 2) 0 1 = 6 := by
  rw [growthBound, Fin.prod_univ_two, schatten_layer (by norm_num), schatten_layer (by norm_num),
    pair_zero, pair_one]
  norm_num

theorem growthBound_fails : growthBound 4 (fun _ => pair 1 2) 0 1 ≠ 2 := by
  rw [growthBound_holds]
  norm_num

theorem criticalSet_holds : pair 1 1 ∈ criticalSet 4 unitTarget := critical_ones (by norm_num)

theorem criticalSet_fails : ¬ pair 0 0 ∈ criticalSet 4 unitTarget := zero_not_critical

theorem maxCriticalSet_holds : pair 1 1 ∈ maxCriticalSet 4 unitTarget :=
  ⟨critical_ones (by norm_num), fun W _ => by
    rw [align_ones_pos (by norm_num) one_pos one_pos]
    exact align_ones_le (by norm_num) W⟩

theorem maxCriticalSet_fails : ¬ pair 0 0 ∈ maxCriticalSet 4 unitTarget := fun H => zero_not_critical H.1

theorem approaches_holds : Approaches (fun t => t⁻¹ • pair (1 + t) (2 + t)) {pair 1 1} :=
  approaches_ones (p := 4) (by norm_num) (earlyFlow_pair (by norm_num) one_pos two_pos)
    (by rw [pair_zero]; norm_num) (by rw [pair_one]; norm_num)

theorem approaches_fails : ¬ Approaches (fun _ => pair 0 0) {pair 1 1} := fun H => by
  obtain ⟨t, ht⟩ := (H (Metric.ball (pair 1 1) 1) Metric.isOpen_ball (by simp)).exists
  rw [Metric.mem_ball, dist_pair_lt one_pos] at ht
  norm_num at ht

theorem isStableDirection_holds : IsStableDirection 4 unitTarget {pair 1 1} := stable_ones (by norm_num)

theorem isStableDirection_fails : ¬ IsStableDirection 4 unitTarget {pair 0 0} :=
  not_stable_zero (by norm_num)

theorem isAsymptoticallyStableDirection_holds :
    IsAsymptoticallyStableDirection 4 unitTarget {pair 1 1} := by
  refine ⟨stable_ones (by norm_num), Metric.ball (pair 1 1) 1, Metric.isOpen_ball, by simp,
    fun W hW h0 => ?_⟩
  rw [Metric.mem_ball, eq_pair (W 0), dist_pair_lt one_pos] at h0
  exact approaches_ones (by norm_num) hW (by linarith [(abs_lt.1 h0.1).1]) (by linarith [(abs_lt.1 h0.2).1])

theorem isAsymptoticallyStableDirection_fails :
    ¬ IsAsymptoticallyStableDirection 4 unitTarget {pair 0 0} :=
  fun H => not_stable_zero (by norm_num) H.1

/-! ## Special families of weights -/

theorem diagLayers_holds :
    diagLayers (h := ones) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun l _ => ![2, 3] l) = pair 2 3 :=
  diagLayers_ones _

theorem diagLayers_fails :
    diagLayers (h := ones) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun l _ => ![2, 3] l) ≠ pair 3 2 := by
  rw [diagLayers_holds, Ne, pair_inj]
  norm_num

theorem isAlignedFrame_holds : IsAlignedFrame (h := twos) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  twos_frame

theorem isAlignedFrame_fails : ¬ IsAlignedFrame (h := twos) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (-1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) := fun H => by
  have := congrFun (congrFun H.2.1 0) 0
  norm_num at this

theorem isSingularFrame_holds : IsSingularFrame (h := twos) diagTarget ![2, 1]
    (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨fun _ => by simp, by simp, by simp⟩

theorem isSingularFrame_fails : ¬ IsSingularFrame (h := twos) diagTarget ![1, 1]
    (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) := fun H => by
  have := congrFun (congrFun H.2.1 0) 0
  simp at this

theorem isAlignedSolution_holds : IsAlignedSolution 4 unitTarget
    (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 / 2) (fun _ => 1) (fun t _ => min (1 / 2 + t) 1) := by
  refine ⟨by simpa only [diagLayers_ones] using flow_holds, ?_⟩
  funext i
  norm_num

theorem isAlignedSolution_fails : ¬ IsAlignedSolution 4 unitTarget
    (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 / 2) (fun _ => 1) (fun _ _ => 1 / 2) := fun H =>
  flow_fails (by simpa only [diagLayers_ones] using H.1)

theorem modeFraction_holds : modeFraction 2 ![4, 1] ![1, 1] 0 = 1 / 2 := by
  have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  simp only [modeFraction, Nat.cast_ofNat, Matrix.cons_val_zero, h1]

theorem modeFraction_fails : modeFraction 2 ![4, 1] ![1, 1] 0 ≠ 1 := by
  rw [modeFraction_holds]
  norm_num

theorem clockRate_holds : clockRate 2 2 (1 / 2) = 8 / 3 := by
  have h1 : (-(1 / ((2 : ℝ) - 1))) = -1 := by norm_num
  rw [clockRate, h1, Real.rpow_neg_one]
  norm_num

theorem clockRate_fails : clockRate 2 2 (1 / 2) ≠ 3 / 8 := by
  rw [clockRate_holds]
  norm_num

theorem modeClock_holds : modeClock 2 0 1 = 1 / 4 := by
  have h1 : ∀ x : ℝ, clockRate 2 0 x = x - x ^ 3 := fun x => by
    have h2 : (-(1 / ((0 : ℝ) - 1))) = 1 := by norm_num
    rw [clockRate, h2, Real.rpow_one]
    ring
  simp only [modeClock, h1]
  have i1 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => x ^ 3) volume 0 1 := (continuous_pow 3).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i1 i2, integral_id, integral_pow]
  norm_num

theorem modeClock_fails : modeClock 2 0 1 ≠ 0 := by
  rw [modeClock_holds]
  norm_num

theorem orderExponent_holds : orderExponent 2 3 = 1 / 4 := by
  norm_num [orderExponent]

theorem orderExponent_fails : orderExponent 2 5 ≠ 1 / 4 := by
  norm_num [orderExponent]

theorem twoModeVector_holds : twoModeVector (h := ones) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 10)
    (fun _ _ => 7) 2 3 0 = fun _ => 32 := by
  rw [twoModeVector, Function.update_of_ne (by decide), Function.update_self]
  funext i
  norm_num

theorem twoModeVector_fails : twoModeVector (h := ones) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 10)
    (fun _ _ => 7) 2 3 0 ≠ fun _ => 7 := by
  rw [twoModeVector_holds]
  intro H
  have := congrFun H 0
  norm_num at this

theorem twoModeLayers_holds : twoModeLayers (h := ones) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 10)
    (fun _ _ => 1) 2 3 9 = pair 32 5 := by
  rw [eq_pair (twoModeLayers _ _ _ _ _ _ _ _), pair_inj]
  constructor
  · change (if _ then (1 : ℝ) else 9) * 1 * twoModeVector _ _ _ _ _ _ _ 0 0 = 32
    rw [ite_eq_left (show Fin.castSucc 0 = 0 ∨ Fin.succ 0 = Fin.last 2 by decide), twoModeVector, Function.update_of_ne (by decide),
      Function.update_self]
    norm_num
  · change (if _ then (1 : ℝ) else 9) * twoModeVector _ _ _ _ _ _ _ (Fin.last 2) 0 * 1 = 5
    rw [ite_eq_left (show Fin.castSucc 1 = 0 ∨ Fin.succ 1 = Fin.last 2 by decide), twoModeVector,
      Function.update_self]
    norm_num

theorem twoModeLayers_fails : twoModeLayers (h := ones) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 10)
    (fun _ _ => 1) 2 3 9 ≠ pair 1 1 := by
  rw [twoModeLayers_holds, Ne, pair_inj]
  norm_num

end Sanity

end SchattenPDeepLinearCriticalExponents
