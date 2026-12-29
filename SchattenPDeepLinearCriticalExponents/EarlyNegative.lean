/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import SchattenPDeepLinearCriticalExponents.GradientIneq
public import SchattenPDeepLinearCriticalExponents.SpeedLimit
public import SchattenPDeepLinearCriticalExponents.Certificate

/-!
# Negative alignment ends in bounded time

Lemma 2 of the written proof, for `L ≥ 2`, `1 < p < ∞` and a target of rank `r ≥ 1`: a solution of
the early flow with `⟨M, P⟩ < 0` at the start reaches `⟨M, P⟩ = 0` within a time that depends only
on `L`, `p`, `r`, the smallest nonzero singular value of `M` and the initial value of `⟨M, P⟩`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

theorem amgm {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ) (hz : ∀ l, 0 ≤ z l) :
    L * (∏ l, z l) ^ (1 / (L : ℝ)) ≤ ∑ l, z l := by
  have h0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin L => 1 / (L : ℝ)) z
    (fun _ _ => by positivity) (by simp [h0.ne']) fun l _ => hz l
  rw [Real.finsetProd_rpow _ _ fun l _ => hz l, ← Finset.mul_sum] at h1
  calc _ ≤ L * (1 / (L : ℝ) * ∑ l, z l) := mul_le_mul_of_nonneg_left h1 h0.le
    _ = _ := by field_simp

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem pot_zero (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) :
    pot M 0 W = frob M (net W) := by rw [pot]; ring

theorem res_zero (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : res M 0 W = M := by
  rw [res, zero_smul, sub_zero]

theorem rate_zero (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) :
    rate p M 0 W = ∑ l, dnorm p (grad M W l) := by simp only [rate, res_zero]

/-- Lemma 1 in the form that Lemma 2 needs. -/
theorem rate_zero_ge (hL : 0 < L) {r : ℕ} (hr : 0 < r) {p : ℝ≥0∞} (hp : 1 < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (W : Layers h) :
    L * (s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ / r ^ (L - 1) * |frob M (net W)| ^ (L - 1)) ^ (1 / (L : ℝ)) ≤
      rate p M 0 W := by
  have hr' : (0 : ℝ) < r ^ (L - 1) := by have : (0 : ℝ) < r := by exact_mod_cast hr
                                         positivity
  have hσ := hM.2.2.2.1 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have h1 := gradient_inequality hL hr hM W
  rw [rate_zero]
  refine le_trans ?_ ((amgm hL (fun l => sval (grad M W l) 0) fun l => sval_nonneg _ _).trans
    (Finset.sum_le_sum fun l _ => sval_le_dnorm hp _ 0))
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hr']
  linarith

end

/-- **Theorem C1, negative alignment ends.** Let `L ≥ 2` and `1 < p < ∞`. There is a constant `C` that
depends only on `r`, `p` and `L` such that for all widths and every target of rank `r ≥ 1`, every
solution of the early flow with `⟨M, P(W(0))⟩ < 0` reaches `⟨M, P⟩ = 0` within the time `C (|⟨M,
P(W(0))⟩| / s_r) ^ (1/L)`, where `s_r` is the smallest nonzero singular value of the target. -/
theorem early_negative_alignment_ends {L : ℕ} (hL : 2 ≤ L) {r : ℕ} (hr : 0 < r) (p : ℝ≥0) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ) (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ),
      IsCompactSVD M U s V → ∀ W : ℝ → Layers h, EarlyFlow p M W → frob M (net (W 0)) < 0 →
        ∃ t : ℝ, 0 ≤ t ∧
          t ≤ C * (|frob M (net (W 0))| / s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) ^ (1 / (L : ℝ)) ∧
          frob M (net (W t)) = 0 := by
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hR : (0 : ℝ) < r ^ (L - 1) := by positivity
  have hp1 : (1 : ℝ≥0∞) < p := coe_gt hp
  refine ⟨((r : ℝ) ^ (L - 1)) ^ (1 / (L : ℝ)), by positivity, ?_⟩
  intro h M U s V hM W hW hneg
  have hG := earlyFlow_iff_gflow.1 hW
  set σ := s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ with hσd
  have hσ : 0 < σ := hM.2.2.2.1 _
  set f : ℝ → ℝ := fun t => frob M (net (W t)) with hf
  have hfp : ∀ t, pot M 0 (W t) = f t := fun t => pot_zero M (W t)
  have hAC : IsAC f := by
    have := isAC_pot M 0 hW.1
    simpa only [pot_zero] using this
  change f 0 < 0 at hneg
  set k : ℝ := (σ / r ^ (L - 1)) ^ (1 / (L : ℝ)) with hk
  have hk0 : 0 < k := by positivity
  set T : ℝ := ((r : ℝ) ^ (L - 1)) ^ (1 / (L : ℝ)) * (|f 0| / σ) ^ (1 / (L : ℝ)) with hT
  have hT0 : 0 ≤ T := by positivity
  have hkT : k * T = (-f 0) ^ (1 / (L : ℝ)) := by
    rw [hk, hT, ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
      abs_of_neg hneg]
    congr 1
    field_simp
  have hcont : ContinuousOn f (Icc 0 T) := hAC.continuousOn le_rfl hT0
  by_cases hfT : 0 ≤ f T
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hT0 hcont (show (0 : ℝ) ∈ Icc (f 0) (f T) from ⟨hneg.le, hfT⟩)
    exact ⟨t, ht.1, ht.2, h0⟩
  exfalso
  push Not at hfT
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b := fun a b ha hab => by
    have := hG.mono_pot hp1 ha hab
    rwa [hfp, hfp] at this
  have hmem : ∀ t ∈ Icc 0 T, f t ∈ Icc (f 0) (f T) := fun t ht => ⟨hmono _ _ le_rfl ht.1, hmono _ _ ht.1 ht.2⟩
  have hg : ContDiffOn ℝ 1 (fun x : ℝ => (-x) ^ (1 / (L : ℝ))) (Icc (f 0) (f T)) := fun x hx =>
    (contDiffAt_id.neg.rpow_const_of_ne (by have := hx.2; simp only [id]; linarith)).contDiffWithinAt
  have h1 := ac_comp hT0 (hAC.on le_rfl hT0) hg hmem
  have h2 : AbsolutelyContinuousOnInterval (fun t : ℝ => k * t) 0 T :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ 1 fun t : ℝ => k * t).contDiffOn.absolutelyContinuousOnInterval
  have h3 := ac_anti (f := fun t => (-f t) ^ (1 / (L : ℝ)) + k * t) hT0 (h1.fun_add h2) (by
    filter_upwards [ae_Ioo_of_ae (hG.ae_hasDerivAt_pot hp1) le_rfl (b := T)] with t ht htab
    have h4 := ht htab
    simp only [pot_zero] at h4
    have hft : f t < 0 := lt_of_le_of_lt (hmem t (Ioo_subset_Icc_self htab)).2 hfT
    have hft' : 0 < -f t := by linarith
    refine ⟨_, ((h4.neg).rpow_const (p := 1 / (L : ℝ)) (Or.inl hft'.ne')).add
      ((hasDerivAt_id t).const_mul k), ?_⟩
    have h5 := rate_zero_ge hL0 hr hp1 hM (W t)
    have h6 : (σ / r ^ (L - 1) * |f t| ^ (L - 1)) ^ (1 / (L : ℝ)) = k * (-f t) ^ (1 - 1 / (L : ℝ)) := by
      rw [abs_of_neg hft, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (-f t),
        ← Real.rpow_mul hft'.le, Nat.cast_sub (by omega : 1 ≤ L)]
      congr 2
      field_simp
      simp
    rw [h6] at h5
    have h7 : (-f t) ^ (1 / (L : ℝ) - 1) * (-f t) ^ (1 - 1 / (L : ℝ)) = 1 := by
      rw [← Real.rpow_add hft']; simp
    have h8 : 0 < (-f t) ^ (1 / (L : ℝ) - 1) := by positivity
    have h9 := mul_le_mul_of_nonneg_right h5 h8.le
    have h10 : k ≤ rate p M 0 (W t) * (1 / (L : ℝ)) * (-f t) ^ (1 / (L : ℝ) - 1) := by
      have e : (L : ℝ) * (k * (-f t) ^ (1 - 1 / (L : ℝ))) * (-f t) ^ (1 / (L : ℝ) - 1) = L * k := by
        rw [mul_assoc, mul_assoc, mul_comm ((-f t) ^ (1 - 1 / (L : ℝ))), h7, mul_one]
      rw [e] at h9
      calc k = (L * k) * (1 / (L : ℝ)) := by field_simp
        _ ≤ rate p M 0 (W t) * (-f t) ^ (1 / (L : ℝ) - 1) * (1 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = _ := by ring
    simp only [mul_one, neg_mul]
    change -(rate p M 0 (W t) * (1 / (L : ℝ)) * (-f t) ^ (1 / (L : ℝ) - 1)) + k ≤ 0
    linarith)
  simp only [mul_zero, add_zero] at h3
  rw [hkT] at h3
  have h4 : 0 < (-f T) ^ (1 / (L : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  linarith

end SchattenPDeepLinearCriticalExponents
