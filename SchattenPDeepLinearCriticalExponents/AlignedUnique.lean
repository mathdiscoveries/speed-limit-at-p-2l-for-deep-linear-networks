/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Aligned
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness of aligned balanced solutions

Lemma 8 of the written proof (`aligned_solution`): for `L ≥ 2`, `1 < p < ∞` and a positive start `ε
w` with `(ε w_i) ^ L < s_i` for all `i`, aligned balanced solutions of the flow exist, they are
unique as long as the product differs from the target, and their fractions stay in `(0, 1]`. For
uniqueness, the one-sided Lipschitz estimate applies locally in the region `0 < x_i` and
`x_i ^ L ≤ s_i` for all `i`, with at least one strict upper inequality.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

theorem gam_nonneg {s u : Fin r → ℝ} {i : Fin r} (h0 : 0 < u i) (h1 : u i ^ L ≤ s i) : 0 ≤ gam L s u i :=
  mul_nonneg (sub_nonneg.2 h1) (pow_nonneg h0.le _)

theorem ph_gam {p : ℝ} {s u : Fin r → ℝ} {i : Fin r} (h0 : 0 < u i) (h1 : u i ^ L ≤ s i) :
    ph p (gam L s u i) = (s i - u i ^ L) ^ (1 / (p - 1)) * (u i ^ (L - 1)) ^ (1 / (p - 1)) := by
  rw [ph_of_nonneg (gam_nonneg h0 h1), gam, Real.mul_rpow (sub_nonneg.2 h1) (pow_nonneg h0.le _)]

/-- The normalisation in the scalar field, for the uniqueness in Lemma 8. -/
theorem nrm_inv_lipschitz {p : ℝ} (hp : 1 < p) (s : Fin r → ℝ) {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ gam L s x i)
    (hne : gam L s x ≠ 0) : ∃ (K : ℝ≥0) (t : Set (Fin r → ℝ)), t ∈ 𝓝 x ∧
      LipschitzOnWith K (fun u => (∑ j, gam L s u j ^ (p / (p - 1))) ^ (-(1 / p))) t := by
  have hq : ((1 : ℕ) : ℝ) ≤ p / (p - 1) := by
    rw [Nat.cast_one, le_div_iff₀ (by linarith)]; linarith
  have h1 : ContDiff ℝ 1 fun u : Fin r → ℝ => ∑ j, gam L s u j ^ (p / (p - 1)) := by
    refine ContDiff.sum fun j _ => (Real.contDiff_rpow_const_of_le hq).comp ?_
    unfold gam
    fun_prop
  have h2 : 0 < ∑ j, gam L s x j ^ (p / (p - 1)) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (hx j) _)
      ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (lt_of_le_of_ne (hx i) (Ne.symm hi)) _⟩
  have h3 : ContDiffAt ℝ 1 (fun u : Fin r → ℝ => (∑ j, gam L s u j ^ (p / (p - 1))) ^ (-(1 / p))) x :=
    h1.contDiffAt.rpow_const_of_ne h2.ne'
  exact h3.exists_lipschitzOnWith

theorem nrm_inv_eq {p : ℝ} {s u : Fin r → ℝ} (hu : ∀ i, 0 ≤ gam L s u i) :
    (nrm p (gam L s u))⁻¹ = (∑ j, gam L s u j ^ (p / (p - 1))) ^ (-(1 / p)) := by
  rw [nrm, Real.rpow_neg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hu j) _)]
  congr 3
  funext j
  rw [abs_of_nonneg (hu j)]

/-- The one-sided bound behind the uniqueness in Lemma 8: each component is a product of a locally
Lipschitz factor and a decreasing one. -/
theorem field_onesided (hL : 2 ≤ L) {p : ℝ} (hp : 1 < p) {s x : Fin r → ℝ} (hx : ∀ i, 0 < x i ∧ x i ^ L ≤ s i)
    (hne : gam L s x ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∃ t ∈ 𝓝 x, ∀ u ∈ t, ∀ v ∈ t, (∀ i, 0 < u i ∧ u i ^ L ≤ s i) →
      (∀ i, 0 < v i ∧ v i ^ L ≤ s i) → ∀ i,
        (u i - v i) * ((nrm p (gam L s u))⁻¹ * ph p (gam L s u i) - (nrm p (gam L s v))⁻¹ * ph p (gam L s v i)) ≤
          C * ‖u - v‖ ^ 2 := by
  have he : 0 < 1 / (p - 1) := by have : 0 < p - 1 := by linarith
                                  positivity
  obtain ⟨K, t₁, ht₁, h1⟩ := nrm_inv_lipschitz hp s (fun i => gam_nonneg (hx i).1 (hx i).2) hne
  set N : (Fin r → ℝ) → ℝ := fun u => (∑ j, gam L s u j ^ (p / (p - 1))) ^ (-(1 / p)) with hN
  have h2 : ∀ i, ∃ (K : ℝ≥0) (t : Set ℝ), t ∈ 𝓝 (x i) ∧
      LipschitzOnWith K (fun y : ℝ => (y ^ (L - 1)) ^ (1 / (p - 1))) t := by
    intro i
    have : ContDiffAt ℝ 1 (fun y : ℝ => (y ^ (L - 1)) ^ (1 / (p - 1))) (x i) :=
      (contDiffAt_id.pow (L - 1)).rpow_const_of_ne (pow_pos (hx i).1 _).ne'
    exact this.exists_lipschitzOnWith
  choose K' t' ht' h2 using h2
  have hNc : ContinuousAt N x := (h1.continuousOn).continuousAt ht₁
  have h3 : ∀ᶠ u in 𝓝 x, N u ≤ N x + 1 := hNc.eventually (Iic_mem_nhds (by linarith))
  have h4 : ∀ i, ∀ᶠ u : Fin r → ℝ in 𝓝 x, (u i ^ (L - 1)) ^ (1 / (p - 1)) ≤ (x i ^ (L - 1)) ^ (1 / (p - 1)) + 1 := by
    intro i
    have : ContinuousAt (fun u : Fin r → ℝ => (u i ^ (L - 1)) ^ (1 / (p - 1))) x :=
      ((continuous_apply i).continuousAt.pow (L - 1)).rpow_const (Or.inr he.le)
    exact this.eventually (Iic_mem_nhds (by linarith))
  set A : ℝ := ∑ i, ((x i ^ (L - 1)) ^ (1 / (p - 1)) + 1) with hA
  set B : ℝ := ∑ i, s i ^ (1 / (p - 1)) with hB
  set K₂ : ℝ := ∑ i, (K' i : ℝ) with hK₂
  have hs : ∀ i, 0 ≤ s i := fun i => (pow_nonneg (hx i).1.le L).trans (hx i).2
  have hNx : 0 ≤ N x := Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg
    (gam_nonneg (hx j).1 (hx j).2) _) _
  have hA0 : ∀ i, 0 ≤ (x i ^ (L - 1)) ^ (1 / (p - 1)) + 1 := fun i => by
    have := Real.rpow_nonneg (pow_nonneg (hx i).1.le (L - 1)) (1 / (p - 1)); linarith
  have hB0 : ∀ i, 0 ≤ s i ^ (1 / (p - 1)) := fun i => Real.rpow_nonneg (hs i) _
  have hAi : ∀ i, (x i ^ (L - 1)) ^ (1 / (p - 1)) + 1 ≤ A := fun i =>
    Finset.single_le_sum (fun j _ => hA0 j) (Finset.mem_univ i)
  have hBi : ∀ i, s i ^ (1 / (p - 1)) ≤ B := fun i => Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ i)
  have hKi : ∀ i, (K' i : ℝ) ≤ K₂ := fun i =>
    Finset.single_le_sum (f := fun i => (K' i : ℝ)) (fun j _ => (K' j).2) (Finset.mem_univ i)
  have hA00 : 0 ≤ A := Finset.sum_nonneg fun i _ => hA0 i
  have hB00 : 0 ≤ B := Finset.sum_nonneg fun i _ => hB0 i
  have hK00 : 0 ≤ K₂ := Finset.sum_nonneg fun i _ => (K' i).2
  refine ⟨(N x + 1) * (B * K₂) + K * (B * A), by positivity, _,
    inter_mem (inter_mem ht₁ h3) (inter_mem (eventually_all.2 h4) (eventually_all.2 fun i =>
      (continuous_apply i).continuousAt.eventually (ht' i))), ?_⟩
  rintro u ⟨⟨hu1, hu3⟩, hu4, hu5⟩ v ⟨⟨hv1, hv3⟩, hv4, hv5⟩ hu hv i
  simp only [mem_ofPred_eq] at hu3 hv3 hu4 hv4 hu5 hv5
  rw [nrm_inv_eq fun i => gam_nonneg (hu i).1 (hu i).2, nrm_inv_eq fun i => gam_nonneg (hv i).1 (hv i).2,
    ph_gam (hu i).1 (hu i).2, ph_gam (hv i).1 (hv i).2]
  change (u i - v i) * (N u * _ - N v * _) ≤ _
  have hNu : 0 ≤ N u := Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg
    (gam_nonneg (hu j).1 (hu j).2) _) _
  have hd : |u i - v i| ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
  have hNN : |N u - N v| ≤ K * ‖u - v‖ := by
    have := h1.dist_le_mul u hu1 v hv1
    rwa [Real.dist_eq, dist_eq_norm] at this
  set a : ℝ → ℝ := fun y => (y ^ (L - 1)) ^ (1 / (p - 1)) with ha
  set b : ℝ → ℝ := fun y => (s i - y ^ L) ^ (1 / (p - 1)) with hb
  have haa : |a (u i) - a (v i)| ≤ K₂ * |u i - v i| := by
    have := (h2 i).dist_le_mul _ (hu5 i) _ (hv5 i)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hKi i) (abs_nonneg _))
  have hbb : (u i - v i) * (b (u i) - b (v i)) ≤ 0 := by
    have mono : ∀ y z : ℝ, 0 < y → y ≤ z → z ^ L ≤ s i → b z ≤ b y := fun y z hy hyz hz =>
      Real.rpow_le_rpow (sub_nonneg.2 hz) (by linarith [pow_le_pow_left₀ hy.le hyz L]) he.le
    rcases le_total (u i) (v i) with h' | h'
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [mono _ _ (hu i).1 h' (hv i).2])
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [mono _ _ (hv i).1 h' (hu i).2])
  have hb0 : ∀ y : ℝ, 0 < y → y ^ L ≤ s i → 0 ≤ b y ∧ b y ≤ B := fun y hy hy' =>
    ⟨Real.rpow_nonneg (sub_nonneg.2 hy') _, (Real.rpow_le_rpow (sub_nonneg.2 hy')
      (by linarith [pow_pos hy L]) he.le).trans (hBi i)⟩
  have ha0 : ∀ y : ℝ, 0 < y → 0 ≤ a y := fun y hy => Real.rpow_nonneg (pow_nonneg hy.le _) _
  have hav : a (v i) ≤ A := (hv4 i).trans (hAi i)
  have hau : a (u i) ≤ A := (hu4 i).trans (hAi i)
  obtain ⟨hbv, hbv'⟩ := hb0 _ (hv i).1 (hv i).2
  have key : (u i - v i) * (N u * (b (u i) * a (u i)) - N v * (b (v i) * a (v i))) =
      N u * (a (u i) * ((u i - v i) * (b (u i) - b (v i)))) + N u * (b (v i) * ((u i - v i) * (a (u i) - a (v i)))) +
        (N u - N v) * (u i - v i) * (b (v i) * a (v i)) := by ring
  have hsq : |u i - v i| * |u i - v i| ≤ ‖u - v‖ ^ 2 := by
    rw [sq]; exact mul_le_mul hd hd (abs_nonneg _) (norm_nonneg _)
  have e1 : N u * (a (u i) * ((u i - v i) * (b (u i) - b (v i)))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hNu (mul_nonpos_of_nonneg_of_nonpos (ha0 _ (hu i).1) hbb)
  have e2 : N u * (b (v i) * ((u i - v i) * (a (u i) - a (v i)))) ≤ (N x + 1) * (B * (K₂ * ‖u - v‖ ^ 2)) := by
    have h5 : (u i - v i) * (a (u i) - a (v i)) ≤ K₂ * ‖u - v‖ ^ 2 := by
      calc (u i - v i) * (a (u i) - a (v i)) ≤ |u i - v i| * |a (u i) - a (v i)| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |u i - v i| * (K₂ * |u i - v i|) := by gcongr
        _ = K₂ * (|u i - v i| * |u i - v i|) := by ring
        _ ≤ _ := by gcongr
    have h6 : 0 ≤ K₂ * ‖u - v‖ ^ 2 := by positivity
    calc N u * (b (v i) * ((u i - v i) * (a (u i) - a (v i)))) ≤ N u * (b (v i) * (K₂ * ‖u - v‖ ^ 2)) := by gcongr
      _ ≤ (N x + 1) * (B * (K₂ * ‖u - v‖ ^ 2)) := by gcongr
  have e3 : (N u - N v) * (u i - v i) * (b (v i) * a (v i)) ≤ K * ‖u - v‖ ^ 2 * (B * A) := by
    have h5 : (N u - N v) * (u i - v i) ≤ K * ‖u - v‖ ^ 2 := by
      calc (N u - N v) * (u i - v i) ≤ |N u - N v| * |u i - v i| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ (K * ‖u - v‖) * ‖u - v‖ := by gcongr
        _ = _ := by ring
    have h6 : 0 ≤ a (v i) := ha0 _ (hv i).1
    calc (N u - N v) * (u i - v i) * (b (v i) * a (v i)) ≤ K * ‖u - v‖ ^ 2 * (b (v i) * a (v i)) := by gcongr
      _ ≤ _ := by gcongr
  rw [key]
  calc _ ≤ 0 + (N x + 1) * (B * (K₂ * ‖u - v‖ ^ 2)) + K * ‖u - v‖ ^ 2 * (B * A) := by gcongr
    _ = _ := by ring

theorem gam_eq_zero (hL : 0 < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsAlignedFrame U V Q)
    {u : Fin r → ℝ} (hu : ∀ i, 0 < u i) (h0 : gam L s u = 0) : net (diagLayers Q fun _ => u) = M := by
  obtain ⟨h1, hQ0, hQL⟩ := hQ
  rw [net_diag hL h1, hQ0, hQL]
  conv_rhs => rw [hM.2.2.2.2]
  rw [dec]
  congr 3
  funext i
  have h2 : gam L s u i = 0 := congrFun h0 i
  rw [gam, mul_eq_zero, or_iff_left (pow_pos (hu i) _).ne', sub_eq_zero] at h2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h2]

/-- Uniqueness in Lemma 8, for solutions that agree at time `0`. -/
theorem aligned_unique (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q)
    {u v : ℝ → Fin r → ℝ} (hu : Flow p M fun t => diagLayers Q fun _ => u t)
    (hv : Flow p M fun t => diagLayers Q fun _ => v t) (hub : ∀ t, 0 ≤ t → ∀ i, 0 < u t i ∧ u t i ^ L ≤ s i)
    (hvb : ∀ t, 0 ≤ t → ∀ i, 0 < v t i ∧ v t i ^ L ≤ s i) (h0 : u 0 = v 0) {T : ℝ}
    (hne : ∀ t ∈ Ico 0 T, gam L s (u t) ≠ 0) : ∀ t ∈ Icc 0 T, u t = v t := by
  have hL0 : 0 < L := by omega
  have hcu : ContinuousOn u (Icc 0 T) := continuousOn_pi.2 fun i => by
    rcases le_or_gt 0 T with hT | hT
    · exact (aligned_isAC hL0 hQ.1 hu.1 i).continuousOn le_rfl hT
    · rw [Icc_eq_empty (not_le.2 hT)]; exact continuousOn_empty _
  have hcv : ContinuousOn v (Icc 0 T) := continuousOn_pi.2 fun i => by
    rcases le_or_gt 0 T with hT | hT
    · exact (aligned_isAC hL0 hQ.1 hv.1 i).continuousOn le_rfl hT
    · rw [Icc_eq_empty (not_le.2 hT)]; exact continuousOn_empty _
  have hclosed : IsClosed ({t | u t = v t} ∩ Icc 0 T) := by
    have := (hcu.prodMk hcv).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    rwa [inter_comm] at this
  refine hclosed.Icc_subset_of_forall_exists_gt h0 ?_
  rintro t₁ ⟨ht₁, ht₁'⟩ y hy
  have hy' : t₁ < y := hy
  obtain ⟨C, hC, N₀, hN₀, hf⟩ := field_onesided hL (show (1 : ℝ) < p by exact_mod_cast hp) (hub t₁ ht₁'.1)
    (hne t₁ ht₁')
  have hgc : Continuous fun x : Fin r → ℝ => gam L s x := by unfold gam; fun_prop
  set N := N₀ ∩ {x | gam L s x ≠ 0} with hNdef
  have hN : N ∈ 𝓝 (u t₁) := inter_mem hN₀ (hgc.continuousAt.eventually_ne (hne t₁ ht₁'))
  have hcu1 : ContinuousWithinAt u (Icc t₁ T) t₁ :=
    (hcu t₁ ⟨ht₁'.1, ht₁'.2.le⟩).mono (Icc_subset_Icc_left ht₁'.1)
  have hcv1 : ContinuousWithinAt v (Icc t₁ T) t₁ :=
    (hcv t₁ ⟨ht₁'.1, ht₁'.2.le⟩).mono (Icc_subset_Icc_left ht₁'.1)
  have he : ∀ᶠ t in 𝓝[≥] t₁, u t ∈ N ∧ v t ∈ N := by
    rw [← nhdsWithin_Icc_eq_nhdsGE ht₁'.2]
    have ht₁2 : u t₁ = v t₁ := ht₁
    have e1 : ∀ᶠ t in 𝓝[Icc t₁ T] t₁, u t ∈ N := hcu1.eventually hN
    have e2 : ∀ᶠ t in 𝓝[Icc t₁ T] t₁, v t ∈ N := hcv1.eventually (by rw [← ht₁2]; exact hN)
    exact e1.and e2
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 he
  set c := min b (min y T) with hc
  have hc1 : t₁ < c := lt_min hb (lt_min hy' ht₁'.2)
  have h1 : IsAC fun t => ∑ i, (u t i - v t i) * (u t i - v t i) := by
    refine IsAC.sum _ fun i _ => ?_
    have := (aligned_isAC hL0 hQ.1 hu.1 i).add (aligned_isAC hL0 hQ.1 hv.1 i).neg
    simp only [← sub_eq_add_neg] at this
    exact this.mul this
  have hle : ∀ x : Fin r → ℝ, ‖x‖ ^ 2 ≤ ∑ i, x i * x i := by
    intro x
    have hS : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [← Real.sqrt_le_sqrt_iff hS, Real.sqrt_sq (norm_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact Finset.single_le_sum (f := fun i => x i * x i) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h2 := ac_gronwall (k := fun _ => 2 * (r * C)) hc1.le (h1.on ht₁'.1 hc1.le) (by simp) (by
    have hTc : c ≤ T := (min_le_right _ _).trans (min_le_right _ _)
    filter_upwards [ae_Ioo_of_ae (aligned_ode hL hp hQ hu) ht₁'.1 (b := c),
      ae_Ioo_of_ae (aligned_ode hL hp hQ hv) ht₁'.1 (b := c)] with t e1 e2 ht
    obtain ⟨u', d1, -, -, d2⟩ := e1 ht
    obtain ⟨v', d3, -, -, d4⟩ := e2 ht
    have htn := hb' ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have ht0 : 0 ≤ t := ht₁'.1.trans ht.1.le
    refine ⟨_, HasDerivAt.fun_sum fun i _ => ((d1 i).sub (d3 i)).mul ((d1 i).sub (d3 i)), ?_⟩
    have hd := hf _ htn.1.1 _ htn.2.1 (hub t ht0) (hvb t ht0)
    calc ∑ i, ((u' i - v' i) * (u t i - v t i) + (u t i - v t i) * (u' i - v' i))
        = 2 * ∑ i, (u t i - v t i) * (u' i - v' i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 2 * ∑ i : Fin r, C * ‖u t - v t‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) zero_le_two
          rw [d2 htn.1.2 i, d4 htn.2.2 i]
          exact hd i
      _ = 2 * (r * C) * ‖u t - v t‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * (r * C) * ∑ i, (u t i - v t i) * (u t i - v t i) := by
          gcongr; exact hle (u t - v t)) (by
    have : u t₁ = v t₁ := ht₁
    simp [this]) c ⟨hc1.le, le_rfl⟩
  refine ⟨c, ?_, hc1, (min_le_right _ _).trans (min_le_left _ _)⟩
  have h3 : ‖u c - v c‖ ^ 2 ≤ 0 := (hle _).trans h2
  have h4 : ‖u c - v c‖ = 0 := by
    have := sq_nonneg ‖u c - v c‖
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 this)
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

/-- **Aligned balanced solutions.** Let `L ≥ 2`, `1 < p < ∞` and `w_i > 0`, and let `ε > 0` be so small
that `(ε w_i) ^ L < s_i` for all `i`. There is an aligned balanced solution from `ε w`, and any two agree
as long as the product has not reached `M`. Along each of them `0 < c_i ≤ 1` for the mode fractions
`c_i`, and the product is `U diag(s_i c_i ^ L) Vᵀ`. -/
theorem aligned_solution {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : 1 < p) (w : Fin r → ℝ) (hw : ∀ i, 0 < w i) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ i, (ε * w i) ^ L < s i) :
    (∃ u : ℝ → Fin r → ℝ, IsAlignedSolution p M Q ε w u) ∧
    (∀ u u' : ℝ → Fin r → ℝ, IsAlignedSolution p M Q ε w u → IsAlignedSolution p M Q ε w u' →
      ∀ T : ℝ, (∀ t ∈ Ico 0 T, net (diagLayers Q fun _ => u t) ≠ M) → ∀ t ∈ Icc 0 T, u t = u' t) ∧
    (∀ u : ℝ → Fin r → ℝ, IsAlignedSolution p M Q ε w u → ∀ t : ℝ, 0 ≤ t →
      (∀ i, 0 < modeFraction L s (u t) i ∧ modeFraction L s (u t) i ≤ 1) ∧
      net (diagLayers Q fun _ => u t) =
        U * Matrix.diagonal (fun i => s i * modeFraction L s (u t) i ^ L) * Vᵀ) := by
  have hL0 : 0 < L := by omega
  have hF := frame_of_aligned hM hQ
  have hs := hM.2.2.2.1
  have hb : ∀ u : ℝ → Fin r → ℝ, IsAlignedSolution p M Q ε w u → ∀ t, 0 ≤ t → ∀ i, 0 < u t i ∧ u t i ^ L ≤ s i := by
    intro u hu
    refine (aligned_bounds hL hp hs hF hu.1 fun i => ?_).1
    rw [hu.2]
    exact ⟨mul_pos hε (hw i), hsmall i⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, h1, h2⟩ := exists_aligned hL hp hF (ε • w)
    exact ⟨u, h1, h2⟩
  · intro u u' hu hu' T hT
    exact aligned_unique hL hp hF hu.1 hu'.1 (hb u hu) (hb u' hu') (hu.2.trans hu'.2.symm) fun t ht h0 =>
      hT t ht (gam_eq_zero hL0 hM hQ (fun i => (hb u hu t ht.1 i).1) h0)
  · intro u hu t ht
    have hr1 : ∀ i, 0 < s i ^ (1 / (L : ℝ)) := fun i => Real.rpow_pos_of_pos (hs i) _
    have hr2 : ∀ i, (s i ^ (1 / (L : ℝ))) ^ L = s i := fun i => by
      rw [one_div, Real.rpow_inv_natCast_pow (hs i).le hL0.ne']
    refine ⟨fun i => ⟨div_pos (hb u hu t ht i).1 (hr1 i), (div_le_one (hr1 i)).2 ?_⟩, ?_⟩
    · rw [← pow_le_pow_iff_left₀ (hb u hu t ht i).1.le (hr1 i).le hL0.ne', hr2]
      exact (hb u hu t ht i).2
    · rw [net_diag hL0 hQ.1, hQ.2.1, hQ.2.2, dec]
      congr 3
      funext i
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, modeFraction, div_pow, hr2,
        mul_div_cancel₀ _ (hs i).ne']

end

end SchattenPDeepLinearCriticalExponents
