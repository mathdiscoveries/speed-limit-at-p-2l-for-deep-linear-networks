/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.OneAtATime
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The clock of all modes for p > L

Scalar preparations for Theorem C4(i) of the written proof: `K_p(1)` is finite for `p > L ≥ 2`. If
it is finite and `p > 1`, every mode that is incomplete at the start completes at a first time, and
all modes run on one common clock until they complete.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ} {p : ℝ} {s : Fin r → ℝ} {c : ℝ → Fin r → ℝ}

/-- The finiteness of `K_p(1)` in Theorem C4(i). -/
theorem integrable_clockRate (hL : 2 ≤ L) (hp : (L : ℝ) < p) : IntervalIntegrable (clockRate L p) volume 0 1 := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : 0 < L := by omega
  have hp1 : 1 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  set a : ℝ := ((L : ℝ) - 1) / (p - 1) with ha
  set b : ℝ := 1 / (p - 1) with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hp1'.le
  have hb0 : 0 ≤ b := by positivity
  have ha1 : a < 1 := (div_lt_one hp1').2 (by linarith)
  have hb1 : b < 1 := (div_lt_one hp1').2 (by linarith)
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-a)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-b)) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -b) (by linarith)).comp_sub_left 1
    simpa using this.symm
  have h3 := (h1.const_mul ((1 / 2 : ℝ) ^ (-b))).add (h2.const_mul ((1 / 2 : ℝ) ^ (-a)))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h3 ⊢
  refine h3.mono' ((continuousOn_clockRate hL0).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  rw [Real.norm_of_nonneg (clockRate_pos hL0 hx).le, clockRate_eq hL0 hp1 hx]
  have h4 : (1 - x ^ L) ^ (-b) ≤ (1 - x) ^ (-b) := by
    refine Real.rpow_le_rpow_of_nonpos hx1 ?_ (by linarith)
    have := pow_le_of_le_one hx.1.le hx.2.le hL0.ne'
    linarith
  have h5 : 0 ≤ x ^ (-a) := Real.rpow_nonneg hx.1.le _
  have h6 : 0 ≤ (1 - x) ^ (-b) := Real.rpow_nonneg hx1.le _
  refine (mul_le_mul_of_nonneg_left h4 h5).trans ?_
  have h7 : 0 ≤ (1 / 2 : ℝ) ^ (-a) := by positivity
  have h8 : 0 ≤ (1 / 2 : ℝ) ^ (-b) := by positivity
  rcases le_total x (1 / 2) with hx2 | hx2
  · have h9 : (1 - x) ^ (-b) ≤ (1 / 2 : ℝ) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left h9 h5
    have h10 := mul_nonneg h7 h6
    linarith
  · have h9 : x ^ (-a) ≤ (1 / 2 : ℝ) ^ (-a) := Real.rpow_le_rpow_of_nonpos (by norm_num) hx2 (by linarith)
    have := mul_le_mul_of_nonneg_right h9 h6
    have h10 := mul_nonneg h8 h5
    linarith

theorem modeClock_props (hL : 0 < L) (hi : IntervalIntegrable (clockRate L p) volume 0 1) :
    modeClock L p 0 = 0 ∧ ContinuousOn (modeClock L p) (Icc 0 1) ∧ IsClock L p (modeClock L p) ∧
      StrictMonoOn (modeClock L p) (Icc 0 1) := by
  have h2 : ContinuousOn (modeClock L p) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at this
  have h3 : IsClock L p (modeClock L p) := by
    intro x hx
    have hc := continuousOn_clockRate (p := p) hL
    refine intervalIntegral.integral_hasDerivAt_right (hi.mono_set ?_)
      (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
    rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1.le]
    exact Icc_subset_Icc_right hx.2.le
  refine ⟨by simp [modeClock], h2, h3, strictMonoOn_of_deriv_pos (convex_Icc 0 1) h2 fun x hx => ?_⟩
  rw [interior_Icc] at hx
  rw [(h3 x hx).deriv]
  exact clockRate_pos hL hx

/-- The inverse of the function `K_p`, extended by constants. -/
theorem exists_inverse {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hm : StrictMonoOn f (Icc 0 1)) (h0 : f 0 = 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∈ Icc (0 : ℝ) 1, g (f x) = x) ∧ (∀ y, f 1 ≤ y → g y = 1) ∧
      (∀ y ∈ Ioo 0 (f 1), g y ∈ Ioo (0 : ℝ) 1) := by
  set cl : ℝ → ℝ := fun x => max 0 (min x 1) with hcl
  have hcl1 : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcl2 : ∀ x ∈ Icc (0 : ℝ) 1, cl x = x := fun x hx => by rw [hcl]; simp only; rw [min_eq_left hx.2, max_eq_right hx.1]
  have hclc : Continuous cl := by fun_prop
  set F : ℝ → ℝ := fun x => f (cl x) + (x - cl x) with hF
  have hFc : Continuous F := (hf.comp_continuous hclc hcl1).add (continuous_id.sub hclc)
  have hFm : StrictMono F := by
    intro x y hxy
    have h1 : cl x ≤ cl y := max_le_max le_rfl (min_le_min hxy.le le_rfl)
    have h2 : x - cl x ≤ y - cl y := by
      simp only [hcl]
      rcases max_cases 0 (min x 1) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases min_cases x 1 with ⟨a3, a4⟩ | ⟨a3, a4⟩ <;>
      rcases max_cases 0 (min y 1) with ⟨a5, a6⟩ | ⟨a5, a6⟩ <;> rcases min_cases y 1 with ⟨a7, a8⟩ | ⟨a7, a8⟩ <;> linarith
    rcases h1.eq_or_lt with h3 | h3
    · change f (cl x) + (x - cl x) < f (cl y) + (y - cl y)
      rw [h3]; linarith
    · exact add_lt_add_of_lt_of_le (hm (hcl1 x) (hcl1 y) h3) h2
  have hFt : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono (f := fun x => x - 1) (fun x => ?_) (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h1 : 0 ≤ f (cl x) := h0 ▸ hm.monotoneOn ⟨le_rfl, zero_le_one⟩ (hcl1 x) (hcl1 x).1
    have h2 := (hcl1 x).2
    change x - 1 ≤ f (cl x) + (x - cl x)
    linarith
  have hFb : Tendsto F atBot atBot := by
    refine tendsto_atBot_mono (f := fun x => x + f 1) (fun x => ?_) (tendsto_atBot_add_const_right _ _ tendsto_id)
    have h1 : f (cl x) ≤ f 1 := hm.monotoneOn (hcl1 x) ⟨zero_le_one, le_rfl⟩ (hcl1 x).2
    have h2 := (hcl1 x).1
    change f (cl x) + (x - cl x) ≤ x + f 1
    linarith
  set e := hFm.orderIsoOfSurjective F (hFc.surjective hFt hFb) with he
  have he1 : ∀ x, e.symm (F x) = x := fun x => e.symm_apply_apply x
  have hF1 : ∀ x ∈ Icc (0 : ℝ) 1, F x = f x := fun x hx => by
    change f (cl x) + (x - cl x) = f x
    rw [hcl2 x hx, sub_self, add_zero]
  have hF0 : e.symm 0 = 0 := by
    have := he1 0
    rwa [hF1 0 ⟨le_rfl, zero_le_one⟩, h0] at this
  have hF1' : e.symm (f 1) = 1 := by rw [← hF1 1 ⟨zero_le_one, le_rfl⟩]; exact he1 1
  refine ⟨fun y => cl (e.symm y), hclc.comp e.symm.continuous, fun x hx => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · simp only
    rw [← hF1 x hx, he1, hcl2 x hx]
  · have h1 : 1 ≤ e.symm y := by rw [← hF1']; exact e.symm.monotone hy
    simp only [hcl]
    rw [min_eq_right h1, max_eq_right zero_le_one]
  · have h1 : 0 < e.symm y := by rw [← hF0]; exact e.symm.strictMono hy.1
    have h2 : e.symm y < 1 := by rw [← hF1']; exact e.symm.strictMono hy.2
    simp only
    rw [hcl2 _ ⟨h1.le, h2.le⟩]
    exact ⟨h1, h2⟩

/-- The completion times of Theorem C4(i). -/
theorem IsFrac.exists_completion (hL : 0 < L) (hp : 1 < p) (hs : ∀ i, 0 < s i)
    (hi : IntervalIntegrable (clockRate L p) volume 0 1) (hc : IsFrac L p s c) {i : Fin r} (h0 : c 0 i < 1) :
    ∃ T, 0 < T ∧ c T i = 1 ∧ ∀ t ∈ Ico 0 T, c t i < 1 := by
  obtain ⟨hK0, hKc, hK, hKm⟩ := modeClock_props hL hi
  have hB : 0 < s i ^ orderExponent L p * (nmax L p s)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos (hs i) _) (inv_pos.2 (nrm_pos fun h0 => (amp_pos (hs i)).ne' (congrFun h0 i)))
  set B := s i ^ orderExponent L p * (nmax L p s)⁻¹
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmem : ∀ t, 0 ≤ t → c t i ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨(hc.pos t ht i).le, hc.le t ht i⟩
  have hK1 : 0 < modeClock L p 1 := by rw [← hK0]; exact hKm h01 h11 one_pos
  obtain ⟨T, hT, hT'⟩ : ∃ T, 0 ≤ T ∧ c T i = 1 := by
    by_contra hcon
    push Not at hcon
    have ht : 0 ≤ (modeClock L p 1 + 1) / B := by positivity
    have h1 := hc.clock_growth hL hp hs hK ht (lt_of_le_of_ne (hc.le _ ht i) (hcon _ ht))
    rw [mul_div_cancel₀ _ hB.ne'] at h1
    have h2 := hKm.monotoneOn (hmem _ ht) h11 (hc.le _ ht i)
    have h3 := hKm.monotoneOn h01 (hmem 0 le_rfl) (hc.pos 0 le_rfl i).le
    linarith
  have hcl : IsCompact (Icc 0 T ∩ (fun t => c t i) ⁻¹' {1}) :=
    isCompact_Icc.of_isClosed_subset ((hc.continuousOn i hT).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨T₀, ⟨h1, h2⟩, h3⟩ := hcl.exists_isLeast ⟨T, ⟨hT, le_rfl⟩, hT'⟩
  replace h2 : c T₀ i = 1 := h2
  refine ⟨T₀, h1.1.lt_of_ne ?_, h2, fun t ht => lt_of_le_of_ne (hc.le t ht.1 i) fun h4 => ?_⟩
  · rintro h
    rw [← h] at h2
    exact h0.ne h2
  · exact absurd (h3 ⟨⟨ht.1, ht.2.le.trans h1.2⟩, h4⟩) (not_le.2 ht.2)

/-- The common clock of Theorem C4(i). After the last completion, in mode `j`, the proof lets it run on
at unit speed. -/
theorem IsFrac.exists_clock (hr : 0 < r) (hL : 0 < L) (hp : 1 < p) (hs : ∀ i, 0 < s i)
    (hi : IntervalIntegrable (clockRate L p) volume 0 1) (hc : IsFrac L p s c) (h0 : ∀ i, c 0 i < 1) :
    ∃ (T : Fin r → ℝ) (S : ℝ → ℝ) (j : Fin r), (∀ i, 0 < T i ∧ T i ≤ T j ∧ c (T i) i = 1 ∧ ∀ t ∈ Ico 0 (T i), c t i < 1) ∧
      S 0 = 0 ∧ StrictMonoOn S (Ici 0) ∧ ContinuousOn S (Icc 0 (T j)) ∧
      (∀ i, ∀ t ∈ Icc 0 (T i), modeClock L p (c t i) - modeClock L p (c 0 i) = s i ^ orderExponent L p * S t) ∧
      (∀ b ∈ Ico 0 (T j), AbsolutelyContinuousOnInterval S 0 b) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo 0 (T j) → HasDerivAt S (nfrac L p s (c t))⁻¹ t := by
  obtain ⟨hK0, hKc, hK, hKm⟩ := modeClock_props hL hi
  choose T hT0 hT1 hT2 using fun i => hc.exists_completion hL hp hs hi (h0 i)
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max T
  have hmem : ∀ i t, 0 ≤ t → c t i ∈ Icc (0 : ℝ) 1 := fun i t ht => ⟨(hc.pos t ht i).le, hc.le t ht i⟩
  have hsk : ∀ i, 0 < s i ^ orderExponent L p := fun i => Real.rpow_pos_of_pos (hs i) _
  have hcK : ∀ i b, 0 ≤ b → ContinuousOn (fun t => modeClock L p (c t i)) (Icc 0 b) := fun i b hb =>
    hKc.comp (hc.continuousOn i hb) fun t ht => hmem i t ht.1
  set A : ℝ → ℝ := fun t => (s j ^ orderExponent L p)⁻¹ * (modeClock L p (c t j) - modeClock L p (c 0 j)) with hA
  set S : ℝ → ℝ := fun t => A t + max 0 (t - T j) with hS
  have hSA : ∀ t, t ≤ T j → S t = A t := fun t ht => by
    simp only [hS]; rw [max_eq_left (by linarith), add_zero]
  have hB : 0 < s j ^ orderExponent L p * (nmax L p s)⁻¹ :=
    mul_pos (hsk j) (inv_pos.2 (nrm_pos fun h0 => (amp_pos (hs j)).ne' (congrFun h0 j)))
  have hAc : ∀ b, 0 ≤ b → ContinuousOn A (Icc 0 b) := fun b hb =>
    continuousOn_const.mul ((hcK j b hb).sub continuousOn_const)
  have hAm : ∀ a b, 0 ≤ a → a ≤ b → A a ≤ A b := fun a b ha hab => by
    have := hKm.monotoneOn (hmem j a ha) (hmem j b (ha.trans hab)) (hc.mono a b ha hab j)
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (hsk j).le)
  refine ⟨T, S, j, fun i => ⟨hT0 i, hj i, hT1 i, hT2 i⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSA 0 (hT0 j).le]; simp [hA]
  · intro a ha b hb hab
    replace ha : 0 ≤ a := ha
    rcases lt_or_ge a (T j) with h1 | h1
    · obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hab h1)
      have h2 := hc.clock_growth' hL hp hs hK ha hm1.le (hT2 j m ⟨ha.trans hm1.le, hm2.trans_le (min_le_right _ _)⟩)
      have h3 : 0 < s j ^ orderExponent L p * (nmax L p s)⁻¹ * (m - a) := mul_pos hB (by linarith)
      have h4 : A a < A m := mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 (hsk j))
      have h5 := hAm m b (ha.trans hm1.le) (hm2.le.trans (min_le_left _ _))
      have h6 : max 0 (a - T j) ≤ max 0 (b - T j) := max_le_max le_rfl (by linarith)
      simp only [hS]; linarith
    · have h5 := hAm a b ha hab.le
      simp only [hS]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith
  · exact ((hAc _ (hT0 j).le).congr fun t ht => hSA t ht.2)
  · intro i
    have h1 : EqOn (fun t => modeClock L p (c t i) - modeClock L p (c 0 i)) (fun t => s i ^ orderExponent L p * A t)
        (Ico 0 (T i)) := by
      intro t ht
      have h2 := hc.clock_rel hL hs hK ht.1 (hT2 i t ht) (hT2 j t ⟨ht.1, ht.2.trans_le (hj i)⟩)
      simp only [hA]
      rw [← h2, mul_inv_cancel_left₀ (hsk i).ne']
    have h2 := h1.of_subset_closure ((hcK i _ (hT0 i).le).sub continuousOn_const)
      (continuousOn_const.mul (hAc _ (hT0 i).le)) Ico_subset_Icc_self (by rw [closure_Ico (hT0 i).ne])
    intro t ht
    rw [hSA t (ht.2.trans (hj i))]
    exact h2 ht
  · intro b hb
    have h1 := ((hc.ac_clock hL hK le_rfl hb.1 (hT2 j b hb)).fun_sub
      ((LipschitzWith.const (modeClock L p (c 0 j))).lipschitzOnWith (s := uIcc 0 b)).absolutelyContinuousOnInterval).const_mul
        (s j ^ orderExponent L p)⁻¹
    have h2 : LipschitzWith 1 fun t : ℝ => max 0 (t - T j) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      have := abs_max_sub_max_le_abs (x - T j) (y - T j) 0
      rw [max_comm 0, max_comm 0]
      refine this.trans (le_of_eq ?_)
      congr 1; ring
    exact h1.fun_add h2.lipschitzOnWith.absolutelyContinuousOnInterval
  · filter_upwards [ae_Ioo_of_ae (hc.clock_deriv hL hK) le_rfl (b := T j)] with t ht htT
    have h1 := ((ht htT j (hT2 j t ⟨htT.1.le, htT.2⟩)).sub_const (modeClock L p (c 0 j))).const_mul (s j ^ orderExponent L p)⁻¹
    rw [inv_mul_cancel_left₀ (hsk j).ne'] at h1
    exact h1.congr_of_eventuallyEq ((Iio_mem_nhds htT.2 |> eventually_of_mem) fun x hx => hSA x (le_of_lt hx))

end

end SchattenPDeepLinearCriticalExponents
