/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Clock
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One mode at a time

Theorem C4(ii) of the written proof, for `L ≥ 2`, `1 < p ≤ L` and aligned balanced starts `ε w` with
all `w_i > 0`: the primitives of the clock rate diverge at `0`, and the mode with the smallest
leading coefficient at the start wins, if there is only one such mode.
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

theorem clockRate_eq (hL : 0 < L) (hp : 1 < p) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    clockRate L p x = x ^ (-(((L : ℝ) - 1) / (p - 1))) * (1 - x ^ L) ^ (-(1 / (p - 1))) := by
  rw [clockRate, Real.mul_rpow (pow_nonneg hx.1.le _) (sub_nonneg.2 (pow_le_one₀ hx.1.le hx.2.le)),
    ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le, Nat.cast_sub hL, Nat.cast_one]
  congr 2
  ring

theorem isClock_half (hL : 0 < L) : IsClock L p fun x => ∫ y in (1 / 2 : ℝ)..x, clockRate L p y := by
  intro x hx
  have hc := continuousOn_clockRate (p := p) hL
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable (hc.mono ?_)) ?_
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
  · exact (convex_Ioo (0 : ℝ) 1).ordConnected.uIcc_subset hh hx
  · exact hc.stronglyMeasurableAtFilter isOpen_Ioo x hx

/-- Comparison of the clock with the primitive `E` of its leading power near `0`, from below. -/
theorem clock_ge (hL : 0 < L) (hp : 1 < p) {P E : ℝ → ℝ} (hP : IsClock L p P)
    (hE : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt E (x ^ (-(((L : ℝ) - 1) / (p - 1)))) x) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < 1) : E y - E x ≤ P y - P x := by
  have h1 : MonotoneOn (fun x => P x - E x) (Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) (fun z hz => ((hP z hz).fun_sub (hE z hz)).continuousAt.continuousWithinAt)
      (fun z hz => ((hP z (interior_subset hz)).sub (hE z (interior_subset hz))).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    replace hz := interior_subset hz
    rw [((hP z hz).fun_sub (hE z hz)).deriv, sub_nonneg, clockRate_eq hL hp hz]
    refine le_mul_of_one_le_right (Real.rpow_nonneg hz.1.le _) (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (sub_pos.2 (pow_lt_one₀ hz.1.le hz.2 hL.ne')) (by linarith [pow_pos hz.1 L]) ?_)
    have : 0 < p - 1 := by linarith
    exact neg_nonpos.2 (by positivity)
  have := h1 ⟨hx, hxy.trans_lt hy⟩ ⟨hx.trans_le hxy, hy⟩ hxy
  simp only at this
  linarith

/-- The comparison of `clock_ge` from above. The factor tends to one with `δ`. -/
theorem clock_le (hL : 0 < L) (hp : 1 < p) {P E : ℝ → ℝ} (hP : IsClock L p P)
    (hE : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt E (x ^ (-(((L : ℝ) - 1) / (p - 1)))) x) {x δ : ℝ} (hx : 0 < x) (hxy : x ≤ δ)
    (hδ : δ < 1) : P δ - P x ≤ (1 - δ ^ L) ^ (-(1 / (p - 1))) * (E δ - E x) := by
  set m := (1 - δ ^ L) ^ (-(1 / (p - 1))) with hm
  have hsub : ∀ z ∈ Ioc 0 δ, z ∈ Ioo (0 : ℝ) 1 := fun z hz => ⟨hz.1, hz.2.trans_lt hδ⟩
  have hd : ∀ z ∈ Ioc 0 δ, HasDerivAt (fun x => m * E x - P x) (m * z ^ (-(((L : ℝ) - 1) / (p - 1))) - clockRate L p z) z :=
    fun z hz => ((hE z (hsub z hz)).const_mul m).sub (hP z (hsub z hz))
  have h1 : MonotoneOn (fun x => m * E x - P x) (Ioc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 δ) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    replace hz := interior_subset hz
    rw [(hd z hz).deriv, sub_nonneg, clockRate_eq hL hp (hsub z hz), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz.1.le _)
    refine Real.rpow_le_rpow_of_nonpos (sub_pos.2 (pow_lt_one₀ (hz.1.le.trans hz.2) hδ hL.ne'))
      (by linarith [pow_le_pow_left₀ hz.1.le hz.2 L]) ?_
    have : 0 < p - 1 := by linarith
    exact neg_nonpos.2 (by positivity)
  have := h1 ⟨hx, hxy⟩ ⟨hx.trans_le hxy, le_rfl⟩ hxy
  simp only at this
  linarith

theorem IsFrac.continuousOn (hc : IsFrac L p s c) (i : Fin r) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t => c t i) (Icc 0 T) := (hc.ac i).continuousOn le_rfl hT

/-- Used at the time at which the winning mode reaches the level `θ`. -/
theorem IsFrac.exists_eq (hL : 0 < L) (hp : 1 < p) (hs : ∀ i, 0 < s i) (hc : IsFrac L p s c) {i : Fin r} {θ : ℝ}
    (h0 : c 0 i ≤ θ) (hθ : θ < 1) : ∃ t, 0 ≤ t ∧ c t i = θ := by
  have hP := isClock_half (p := p) hL
  set P := fun x => ∫ y in (1 / 2 : ℝ)..x, clockRate L p y with hPdef
  have hB : 0 < s i ^ orderExponent L p * (nmax L p s)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos (hs i) _) (inv_pos.2 (nrm_pos fun h0 => (amp_pos (hs i)).ne' (congrFun h0 i)))
  set B := s i ^ orderExponent L p * (nmax L p s)⁻¹
  have hθ0 : 0 < θ := (hc.pos 0 le_rfl i).trans_le h0
  obtain ⟨T, hT, hT'⟩ : ∃ T, 0 ≤ T ∧ θ ≤ c T i := by
    by_contra hcon
    push Not at hcon
    have hD : 0 ≤ P θ - P (c 0 i) := sub_nonneg.2
      ((hP.strictMonoOn hL).monotoneOn ⟨hc.pos 0 le_rfl i, h0.trans_lt hθ⟩ ⟨hθ0, hθ⟩ h0)
    have ht : 0 ≤ (P θ - P (c 0 i) + 1) / B := by positivity
    have h1 := hc.clock_growth hL hp hs hP ht ((hcon _ ht).trans hθ)
    rw [mul_div_cancel₀ _ hB.ne'] at h1
    have h2 := (hP.strictMonoOn hL).monotoneOn ⟨hc.pos _ ht i, (hcon _ ht).trans hθ⟩ ⟨hθ0, hθ⟩ (hcon _ ht).le
    linarith
  obtain ⟨t, ht, h1⟩ := intermediate_value_Icc hT (hc.continuousOn i hT) ⟨h0, hT'⟩
  exact ⟨t, ht.1, h1⟩

/-- The scalar core of Theorem C4(ii). `E` is a primitive of the leading power of the clock rate, and `G`
holds the leading coefficients. -/
theorem one_at_a_time_core (hL : 0 < L) (hp : 1 < p) (hs : ∀ i, 0 < s i) {E : ℝ → ℝ}
    (hE : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt E (x ^ (-(((L : ℝ) - 1) / (p - 1)))) x) {v : Fin r → ℝ} (hv : ∀ i, 0 < v i)
    {Λ : ℝ → ℝ} (hΛ : Tendsto Λ (𝓝[>] 0) atTop) {G D : Fin r → ℝ}
    (hG : ∀ i, ∀ ε > 0, -((s i ^ orderExponent L p)⁻¹ * E (ε * v i)) = G i * Λ ε + D i) {i j : Fin r}
    (hij : G j < G i) {θ η : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c : ℝ → Fin r → ℝ, IsFrac L p s c → (∀ i, c 0 i = ε * v i) →
      ∀ t, 0 ≤ t → c t j = θ → c t i ≤ η := by
  have hP := isClock_half (p := p) hL
  set P := fun x => ∫ y in (1 / 2 : ℝ)..x, clockRate L p y with hPdef
  set η' := min η (1 / 2) with hη'
  have hη0 : η' ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  -- choice of `δ`
  have hm : Tendsto (fun δ : ℝ => (1 - δ ^ L) ^ (-(1 / (p - 1))) * G j) (𝓝[>] 0) (𝓝 (G j)) := by
    have h1 : ContinuousAt (fun δ : ℝ => (1 - δ ^ L) ^ (-(1 / (p - 1))) * G j) 0 := by
      refine ContinuousAt.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl ?_)) continuousAt_const
      rw [zero_pow hL.ne']; norm_num
    have h2 := h1.tendsto
    rw [zero_pow hL.ne', sub_zero, Real.one_rpow, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ1, hδ⟩ := ((hm.eventually (gt_mem_nhds hij)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  set m := (1 - δ ^ L) ^ (-(1 / (p - 1)))
  set si := (s i ^ orderExponent L p)⁻¹ with hsi
  set sj := (s j ^ orderExponent L p)⁻¹ with hsj
  have hsi0 : 0 < si := inv_pos.2 (Real.rpow_pos_of_pos (hs i) _)
  have hsj0 : 0 < sj := inv_pos.2 (Real.rpow_pos_of_pos (hs j) _)
  have hlim : Tendsto (fun ε => (G i - m * G j) * Λ ε + (D i - m * D j + si * E η' - sj * (P θ - P δ) - sj * m * E δ))
      (𝓝[>] 0) atTop := tendsto_atTop_add_const_right _ _ (hΛ.const_mul_atTop (by linarith))
  have hsm : ∀ (i : Fin r) {x : ℝ}, 0 < x → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * v i < x := by
    intro i x hx
    have : Tendsto (fun ε : ℝ => ε * v i) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun ε : ℝ => ε * v i := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds hx)
  filter_upwards [hlim.eventually_gt_atTop 0, hsm i hη0.1, hsm j hδ.1, self_mem_nhdsWithin] with ε e1 e2 e3 hε c hc h0 t ht hθt
  have hε0 : (0 : ℝ) < ε := hε
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, h1⟩ := intermediate_value_Icc ht (hc.continuousOn i ht)
    (show η' ∈ Icc (c 0 i) (c t i) from ⟨by rw [h0]; exact e2.le, (min_le_left _ _).trans hcon.le⟩)
  replace h1 : c t₁ i = η' := h1
  have hj1 : c t₁ j ≤ θ := by rw [← hθt]; exact hc.mono t₁ t ht₁.1 ht₁.2 j
  have h2 := hc.clock_rel hL hs hP ht₁.1 (h1.trans_lt hη0.2) (hj1.trans_lt hθ.2)
  rw [h1, h0, h0] at h2
  have h3 := clock_ge hL hp hP hE (mul_pos hε0 (hv i)) e2.le hη0.2
  have h4 := clock_le hL hp hP hE (mul_pos hε0 (hv j)) e3.le hδ.2
  have h5 : P (c t₁ j) ≤ P θ := (hP.strictMonoOn hL).monotoneOn ⟨hc.pos _ ht₁.1 j, hj1.trans_lt hθ.2⟩ hθ hj1
  have h6 := mul_le_mul_of_nonneg_left h3 hsi0.le
  have h7 : sj * (P (c t₁ j) - P (ε * v j)) ≤ sj * (P θ - P δ + m * (E δ - E (ε * v j))) :=
    mul_le_mul_of_nonneg_left (by linarith) hsj0.le
  have h8 := hG i ε hε0
  have h9 : -(sj * E (ε * v j)) * m = (G j * Λ ε + D j) * m := by rw [hG j ε hε0]
  change si * (P η' - P (ε * v i)) = sj * _ at h2
  nlinarith [h2, h6, h7, h8, h9]

end

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

/-- The starts are admissible for Lemma 8 when `ε` is small. -/
theorem eventually_small (hL : 0 < L) {s : Fin r → ℝ} (hs : ∀ i, 0 < s i) (w : Fin r → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (ε * w i) ^ L < s i := by
  refine eventually_all.2 fun i => ?_
  have h1 : Continuous fun ε : ℝ => (ε * w i) ^ L := by fun_prop
  have h2 := h1.tendsto 0
  rw [zero_mul, zero_pow hL.ne'] at h2
  exact (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (hs i))

theorem frac_start {s w : Fin r → ℝ} {ε : ℝ} (i : Fin r) :
    modeFraction L s (ε • w) i = ε * (w i / s i ^ (1 / (L : ℝ))) := by
  rw [modeFraction, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem exists_eps {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, P ε := by
  obtain ⟨ε₀, h1, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h
  exact ⟨ε₀, h1, fun ε hε => h2 hε⟩

/-- **Theorem C4(ii), one mode at a time for `p ≤ L`.** Let `L ≥ 2`. The statement is about aligned
balanced solutions from `ε w`, `w_i > 0`. Let `1 < p < L`, and let `j` be the only index at which `s_i ^
(-1/(p-1)) w_i ^ (-(L-p)/(p-1))` is smallest; or let `p = L` and let `j` be the only index at which `s_i`
is largest. Then for every `θ` in `(0, 1)` and all small `ε > 0`, the fraction `c_j` takes the value `θ`, and
whenever it does, all other fractions are arbitrarily small. -/
theorem modes_one_at_a_time {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : 1 < p) (w : Fin r → ℝ) (hw : ∀ i, 0 < w i) (j : Fin r)
    (hj : (p < L ∧ ∀ i, i ≠ j →
        s j ^ (-(1 / ((p : ℝ) - 1))) * w j ^ (-((L - (p : ℝ)) / (p - 1))) <
          s i ^ (-(1 / ((p : ℝ) - 1))) * w i ^ (-((L - (p : ℝ)) / (p - 1)))) ∨
      (p = L ∧ ∀ i, i ≠ j → s i < s j)) :
    ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ u : ℝ → Fin r → ℝ,
      IsAlignedSolution p M Q ε w u →
        (∃ t : ℝ, 0 ≤ t ∧ modeFraction L s (u t) j = θ) ∧
        ∀ t : ℝ, 0 ≤ t → modeFraction L s (u t) j = θ → ∀ i, i ≠ j →
          |modeFraction L s (u t) i| ≤ η := by
  intro θ hθ η hη
  have hL0 : 0 < L := by omega
  have hs := hM.2.2.2.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp1' : (0 : ℝ) < p - 1 := by linarith
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hσ : ∀ i, 0 < s i ^ (1 / (L : ℝ)) := fun i => Real.rpow_pos_of_pos (hs i) _
  have hv : ∀ i, 0 < w i / s i ^ (1 / (L : ℝ)) := fun i => div_pos (hw i) (hσ i)
  have key : ∀ i, i ≠ j → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c : ℝ → Fin r → ℝ, IsFrac L p s c →
      (∀ i, c 0 i = ε * (w i / s i ^ (1 / (L : ℝ)))) → ∀ t, 0 ≤ t → c t j = θ → c t i ≤ η := by
    intro i hi
    rcases hj with ⟨hpL, hj⟩ | ⟨hpL, hj⟩
    · have hpL' : (p : ℝ) < L := by exact_mod_cast hpL
      set a : ℝ := ((L : ℝ) - 1) / (p - 1) with ha
      have ha1 : 1 < a := by rw [ha, lt_div_iff₀ hp1']; linarith
      have h1a : 1 - a = -((L - (p : ℝ)) / (p - 1)) := by rw [ha]; field_simp; ring
      refine one_at_a_time_core (E := fun x => x ^ (1 - a) / (1 - a)) (Λ := fun ε => (a - 1)⁻¹ * ε ^ (1 - a))
        (G := fun i => s i ^ (-(1 / ((p : ℝ) - 1))) * w i ^ (-((L - (p : ℝ)) / (p - 1)))) (D := 0)
        hL0 hp1 hs ?_ hv ?_ ?_ (hj i hi) hθ hη
      · intro x hx
        have h1 := (Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hx.1.ne')).div_const (1 - a)
        rw [mul_div_cancel_left₀ _ (by linarith : 1 - a ≠ 0), show 1 - a - 1 = -a by ring] at h1
        exact h1
      · exact (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop (inv_pos.2 (by linarith))
      · intro i ε hε
        have h1 : (s i ^ orderExponent L p)⁻¹ * ((s i ^ (1 / (L : ℝ))) ^ (1 - a))⁻¹ = s i ^ (-(1 / ((p : ℝ) - 1))) := by
          rw [← Real.rpow_mul (hs i).le, ← Real.rpow_neg (hs i).le, ← Real.rpow_neg (hs i).le,
            ← Real.rpow_add (hs i), orderExponent, h1a]
          congr 1
          field_simp
          ring
        simp only [Pi.zero_apply, add_zero]
        rw [Real.mul_rpow hε.le (hv i).le, Real.div_rpow (hw i).le (hσ i).le, ← h1, ← h1a]
        have h2 : 1 - a ≠ 0 := by linarith
        have h3 : a - 1 ≠ 0 := by linarith
        field_simp
        ring
    · have hpL' : (p : ℝ) = L := by exact_mod_cast hpL
      have hL1 : (0 : ℝ) < L - 1 := by rw [← hpL']; exact hp1'
      refine one_at_a_time_core (E := Real.log) (Λ := fun ε => -Real.log ε)
        (G := fun i => (s i ^ orderExponent L p)⁻¹)
        (D := fun i => -((s i ^ orderExponent L p)⁻¹ * Real.log (w i / s i ^ (1 / (L : ℝ)))))
        hL0 hp1 hs ?_ hv ?_ ?_ ?_ hθ hη
      · intro x hx
        rw [hpL', div_self hL1.ne', Real.rpow_neg_one]
        exact Real.hasDerivAt_log hx.1.ne'
      · exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      · intro i ε hε
        rw [Real.log_mul hε.ne' (hv i).ne']
        ring
      · have hκ : 0 < orderExponent L p := by
          rw [orderExponent, hpL']
          exact div_pos (by linarith) (mul_pos hL' hL1)
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (hs i) _) (Real.rpow_lt_rpow (hs i).le (hj i hi) hκ)
  have hstart : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (w j / s j ^ (1 / (L : ℝ))) < θ := by
    have h1 : Continuous fun ε : ℝ => ε * (w j / s j ^ (1 / (L : ℝ))) := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_mul] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hθ.1)
  have hall := (eventually_small hL0 hs w).and (hstart.and
    (eventually_all.2 fun i => (Classical.em (i = j)).elim (fun h => Eventually.of_forall fun _ h' => absurd h h')
      fun h => (key i h).mono fun _ e (_ : i ≠ j) => e))
  obtain ⟨ε₀, hε₀, h1⟩ := exists_eps hall
  refine ⟨ε₀, hε₀, fun ε hε u hu => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h1 ε hε
  have hc := hu.isFrac hL hM hQ hp hw hε.1 e1
  have h0 : ∀ i, modeFraction L s (u 0) i = ε * (w i / s i ^ (1 / (L : ℝ))) := fun i => by rw [hu.2]; exact frac_start i
  refine ⟨?_, fun t ht hθt i hi => ?_⟩
  · exact hc.exists_eq hL0 hp1 hs (by rw [h0]; exact e2.le) hθ.2
  · rw [abs_of_pos (hc.pos t ht i)]
    exact e3 i hi _ hc h0 t ht hθt

end

end SchattenPDeepLinearCriticalExponents
