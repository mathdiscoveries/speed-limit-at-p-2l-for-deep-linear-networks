/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Aligned

/-!
# Diagonal solutions of the early flow

Preparations for Theorem C4(iii) of the written proof, for `L ≥ 2` and `1 < p < ∞`: the scalar
equations of solutions of the early flow that are diagonal in a frame of matching singular vectors,
the existence of such solutions from every diagonal start, and the steepest direction when one entry
dominates.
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

/-- The continuity argument for the invariant region of Theorem C4(iii). -/
theorem bootstrap {κ : Type*} [Finite κ] {φ : κ → ℝ → ℝ} (hc : ∀ k, ContinuousOn (φ k) (Ici 0))
    (h : ∀ t, 0 ≤ t → (∀ τ ∈ Ico 0 t, ∀ k, φ k τ ≤ 0) → ∀ k, φ k t < 0) : ∀ t, 0 ≤ t → ∀ k, φ k t < 0 := by
  intro t ht k
  by_contra hcon
  push Not at hcon
  set B : Set ℝ := ⋃ k, (Icc 0 t ∩ φ k ⁻¹' Ici 0) with hB
  have hBc : IsCompact B := isCompact_iUnion fun k => isCompact_Icc.of_isClosed_subset
    (((hc k).mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t₀, h1, h2⟩ := hBc.exists_isLeast ⟨t, mem_iUnion.2 ⟨k, ⟨ht, le_rfl⟩, hcon⟩⟩
  obtain ⟨k₀, h3, h4⟩ := mem_iUnion.1 h1
  refine absurd (h t₀ h3.1 (fun τ hτ k => ?_) k₀) (not_lt.2 h4)
  by_contra h5
  push Not at h5
  exact absurd (h2 (mem_iUnion.2 ⟨k, ⟨hτ.1, hτ.2.le.trans h3.2⟩, h5.le⟩)) (not_le.2 hτ.2)

/-- The entry of the early gradient of layer `l` at diagonal weights. -/
def dgr (s : Fin r → ℝ) (v : Fin L → Fin r → ℝ) (l : Fin L) (i : Fin r) : ℝ := s i * ∏ k ∈ Finset.univ.erase l, v k i

/-- The scalar equations of the early flow on diagonal weights. -/
theorem diag_ode (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q)
    {v : ℝ → Fin L → Fin r → ℝ} (hF : EarlyFlow p M fun t => diagLayers Q (v t)) :
    (∀ l i, IsAC fun t => v t l i) ∧
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∃ v' : Fin L → Fin r → ℝ, (∀ l i, HasDerivAt (fun τ => v τ l i) (v' l i) t) ∧
      ∀ l, dgr s (v t) l ≠ 0 → ∀ i, v' l i = (nrm p (dgr s (v t) l))⁻¹ * ph p (dgr s (v t) l i) := by
  have hp1 := coe_gt hp
  have hF' := earlyFlow_iff_gflow.1 hF
  have h4 : ∀ l i, (fun τ => ∑ x, ∑ y, Q l.succ x i * diagLayers Q (v τ) l x y * Q l.castSucc y i) =
      fun τ => v τ l i := by
    intro l i; ext τ; exact diag_entry (hQ.1 _) (hQ.1 _) (v τ l) i
  refine ⟨fun l i => ?_, ?_⟩
  · rw [← h4]
    exact IsAC.sum _ fun x _ => IsAC.sum _ fun y _ => ((IsAC.const _).mul (hF.1.entry l x y)).mul (IsAC.const _)
  filter_upwards [hF.1.ae_hasDerivAt, hF'.2] with t h1 h2
  set v' : Fin L → Fin r → ℝ := fun l i => ∑ x, ∑ y, Q l.succ x i *
    velocity (fun t => diagLayers Q (v t)) t l x y * Q l.castSucc y i with hv'
  have hder : ∀ l i, HasDerivAt (fun τ => v τ l i) (v' l i) t := by
    intro l i
    have h3 : HasDerivAt (fun τ => ∑ x, ∑ y, Q l.succ x i * diagLayers Q (v τ) l x y * Q l.castSucc y i)
        (v' l i) t := HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ((h1 l x y).const_mul _).mul_const _
    rwa [h4 l i] at h3
  have hvel := velocity_diagLayers Q (v := v) (v' := v') (t := t) hder
  rw [hvel] at h2
  refine ⟨v', hder, fun l hγ i => ?_⟩
  have h3 := (isSteepest_iff_dnorm hp1 _ _ l _).1 (h2 l)
  have hG : grad (res M 0 (diagLayers Q (v t))) (diagLayers Q (v t)) l = dec (Q l.succ) (dgr s (v t) l) (Q l.castSucc) := by
    rw [grad_res_diag hL hQ]
    congr 1; funext i
    rw [zero_mul, sub_zero, dgr]
  rw [hG] at h3
  have hG0 : dec (Q l.succ) (dgr s (v t) l) (Q l.castSucc) ≠ 0 := by
    intro h0
    apply hγ
    ext i
    rw [← diag_entry (hQ.1 l.succ) (hQ.1 l.castSucc) (dgr s (v t) l) i, h0]; simp
  have h5 := eq_sdir hp1 ENNReal.coe_ne_top hG0 h3.1 h3.2
  rw [sdir_dec_signed hp (hQ.1 _) (hQ.1 _)] at h5
  change dec (Q l.succ) (v' l) (Q l.castSucc) = _ at h5
  rw [← diag_entry (hQ.1 l.succ) (hQ.1 l.castSucc) (v' l) i, h5, diag_entry (hQ.1 l.succ) (hQ.1 l.castSucc)]

/-- Diagonal solutions of the early flow exist from every diagonal start. -/
theorem exists_diag (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q)
    (w : Fin L → Fin r → ℝ) : ∃ v : ℝ → Fin L → Fin r → ℝ, EarlyFlow p M (fun t => diagLayers Q (v t)) ∧ v 0 = w := by
  obtain ⟨Y, h1, h2, h3⟩ := exists_gflow_mem (coe_gt hp) M 0 (LinearMap.range (diagLin Q)) (by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, diag_ascent hL hp hQ 0 u _ rfl⟩) (w := diagLin Q w) ⟨w, rfl⟩
  choose! v hv using fun t ht => LinearMap.mem_range.1 (h3 t ht)
  refine ⟨v, ?_, ?_⟩
  · rw [earlyFlow_iff_gflow]
    exact h1.congr (coe_gt hp) hv
  · exact diagLayers_injective hQ.1 ((hv 0 le_rfl).trans h2)

/-- The speeds in the invariant region of Theorem C4(iii). -/
theorem dominant_entry {p : ℝ} (hp : 1 < p) {g : Fin r → ℝ} {j : Fin r} (hj : 0 < g j) {θ : ℝ} (hθ : 0 ≤ θ)
    (hg : ∀ i, i ≠ j → |g i| ≤ θ * g j) :
    (∀ i, i ≠ j → |(nrm p g)⁻¹ * ph p (g i)| ≤ θ ^ (1 / (p - 1))) ∧
    (1 + r * θ ^ (p / (p - 1))) ^ (-(1 / p)) ≤ (nrm p g)⁻¹ * ph p (g j) ∧ (nrm p g)⁻¹ * ph p (g j) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set q := p / (p - 1) with hq
  have hq0 : 0 < q := div_pos hp0 hp1
  have hn : 0 < nrm p g := nrm_pos fun h0 => hj.ne' (congrFun h0 j)
  have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ q) ^ (1 / p) = x ^ (1 / (p - 1)) := fun x hx => by
    rw [← Real.rpow_mul hx, hq]; congr 1; field_simp
  have hge : g j ^ (1 / (p - 1)) ≤ nrm p g := by
    rw [← hpow _ hj.le, nrm]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have := Finset.single_le_sum (f := fun i => |g i| ^ q) (fun i _ => by positivity) (Finset.mem_univ j)
    simpa only [abs_of_pos hj] using this
  have hgj : 0 < g j ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hj _
  have hsg : ∀ x : ℝ, |ph p x| = |x| ^ (1 / (p - 1)) := fun x => by
    have h1 : |sg x| = 1 := by rw [sg]; split_ifs <;> simp
    rw [ph, abs_mul, h1, one_mul, abs_of_nonneg (by positivity)]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 hn), hsg, inv_mul_le_iff₀ hn]
    calc |g i| ^ (1 / (p - 1)) ≤ (θ * g j) ^ (1 / (p - 1)) := Real.rpow_le_rpow (abs_nonneg _) (hg i hi) (by positivity)
      _ = g j ^ (1 / (p - 1)) * θ ^ (1 / (p - 1)) := by rw [Real.mul_rpow hθ hj.le, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hge (by positivity)
  · rw [ph_of_nonneg hj.le, inv_mul_eq_div, le_div_iff₀ hn]
    have hle : nrm p g ≤ (1 + r * θ ^ q) ^ (1 / p) * g j ^ (1 / (p - 1)) := by
      rw [← hpow _ hj.le, ← Real.mul_rpow (by positivity) (by positivity), nrm]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      calc ∑ i, |g i| ^ q ≤ ∑ i, ((if i = j then g j ^ q else 0) + θ ^ q * g j ^ q) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with h
            · rw [h, abs_of_pos hj]; have : 0 ≤ θ ^ q * g j ^ q := by positivity
              linarith
            · rw [zero_add, ← Real.mul_rpow hθ hj.le]
              exact Real.rpow_le_rpow (abs_nonneg _) (hg i h) hq0.le
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j),
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have h0 : 0 < 1 + r * θ ^ q := by positivity
    calc _ ≤ (1 + r * θ ^ q) ^ (-(1 / p)) * ((1 + r * θ ^ q) ^ (1 / p) * g j ^ (1 / (p - 1))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add h0, neg_add_cancel, Real.rpow_zero, one_mul]
  · rw [ph_of_nonneg hj.le, inv_mul_le_iff₀ hn, mul_one]
    exact hge

/-- The relative size of the other entries of the gradient in the region of Theorem C4(iii). -/
theorem region_ratio {s : Fin r → ℝ} (hs : ∀ i, 0 < s i) {j : Fin r} {v : Fin L → Fin r → ℝ} {T η : ℝ}
    (hT : 0 < T) (hη : 0 ≤ η) (h1 : ∀ l, T / 2 ≤ v l j) (h2 : ∀ l i, i ≠ j → |v l i| ≤ η * T) (l : Fin L) :
    0 < dgr s v l j ∧ ∀ i, i ≠ j → |dgr s v l i| ≤ (∑ i, s i) / s j * (2 * η) ^ (L - 1) * dgr s v l j := by
  have hcard : (Finset.univ.erase l).card = L - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  have h3 : (T / 2) ^ (L - 1) ≤ ∏ k ∈ Finset.univ.erase l, v k j := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => h1 k
  have h4 : 0 < (T / 2) ^ (L - 1) := by positivity
  refine ⟨mul_pos (hs j) (h4.trans_le h3), fun i hi => ?_⟩
  have h5 : |∏ k ∈ Finset.univ.erase l, v k i| ≤ (η * T) ^ (L - 1) := by
    rw [Finset.abs_prod, ← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => h2 k i hi
  have h6 : s i ≤ ∑ i, s i := Finset.single_le_sum (fun i _ => (hs i).le) (Finset.mem_univ i)
  have h7 : 0 ≤ ∑ i, s i := (hs i).le.trans h6
  rw [dgr, dgr, abs_mul, abs_of_pos (hs i)]
  calc s i * |∏ k ∈ Finset.univ.erase l, v k i| ≤ (∑ i, s i) * (η * T) ^ (L - 1) :=
        mul_le_mul h6 h5 (abs_nonneg _) h7
    _ = (∑ i, s i) * (2 * η) ^ (L - 1) * (T / 2) ^ (L - 1) := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring
    _ ≤ (∑ i, s i) * (2 * η) ^ (L - 1) * ∏ k ∈ Finset.univ.erase l, v k j :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by have := (hs j).ne'; field_simp

end

end SchattenPDeepLinearCriticalExponents
