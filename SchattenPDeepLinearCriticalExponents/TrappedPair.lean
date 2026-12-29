/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.PairCurve
public import SchattenPDeepLinearCriticalExponents.DiagEarly
public import SchattenPDeepLinearCriticalExponents.DiagRegion

/-!
# Two trapped solutions

Lemma 7 of the written proof for the reduced early flow with `p > 2`: two solutions that stay near
the states of lower rank cannot differ at the start by the same nonzero matrix in both components,
if this matrix is in the range of the projector at a nearby state.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {m r : ℕ}

theorem lowState_ne {s : Fin r → ℝ} {μ R s₁ ε₀ : ℝ} (hμ : 0 < μ) (hs₁ : ∀ i, |s i| ≤ s₁) (hs₁0 : 0 ≤ s₁)
    (hε : s₁ * ε₀ ≤ μ) {c a A : Matrix (Fin m) (Fin r) ℝ} (hc : LowState s μ R c) (ha : nF (a - c) ≤ ε₀) {τ : ℝ}
    (hA : a = τ⁻¹ • A) : a * Matrix.diagonal s ≠ 0 ∧ A * Matrix.diagonal s ≠ 0 := by
  have h1 := (hc.near_gapped hμ hs₁ hs₁0 ha hε le_rfl).2
  have h2 : a * Matrix.diagonal s ≠ 0 := fun h => by rw [h, nF_zero] at h1; linarith
  refine ⟨h2, fun h => h2 ?_⟩
  rw [hA, Matrix.smul_mul, h, smul_zero]

/-- **Lemma 7** for the reduced flow. In the proof, the functional grows at least like the third power of
the time, and it is at most quadratic. -/
theorem no_trapped_pair {p : ℝ≥0} (hp : 2 < p) {s : Fin r → ℝ} {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : ∀ i, s₀ ≤ s i)
    (hs₁0 : 0 < s₁) (hs₁ : ∀ i, |s i| ≤ s₁) {μ : ℝ} (hμ : 0 < μ) {R : ℝ} (hR : 0 ≤ R) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ ε₀ > (0 : ℝ), ∀ T₀ : ℝ, 1 ≤ T₀ → ∀ A B A' B' : ℝ → Matrix (Fin m) (Fin r) ℝ, Reduced p s K₀ A B →
      Reduced p s K₀ A' B' → Trapped s μ R ε₀ T₀ A B → Trapped s μ R ε₀ T₀ A' B' →
      ∀ c z : Matrix (Fin m) (Fin r) ℝ, nF (T₀⁻¹ • A 0 - c) ≤ 2 * ε₀ → nF (T₀⁻¹ • B 0 - c) ≤ 2 * ε₀ →
        nF (T₀⁻¹ • A' 0 - c) ≤ 2 * ε₀ → nF (T₀⁻¹ • B' 0 - c) ≤ 2 * ε₀ → z ≠ 0 →
        Pp μ (c * Matrix.diagonal s) z = z → A 0 - A' 0 = z → B 0 - B' 0 = z → False := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  obtain ⟨κ, hκ, ρ, hρ, ε₁, hε₁, hερ, hε1, hstat, hstart⟩ := static_pair (m := m) hp hs₀ hs hs₁0 hs₁ hμ hR
    (Cw := 2 * projB m r * (projK r μ * (s₁ * (K₀ + R + 1)))) (by
      have := projB_pos m r; have := projK_nonneg r hμ; positivity)
  obtain ⟨ε₀, hε₀, hε₀1, hε₀2⟩ : ∃ ε₀ > (0 : ℝ), ε₀ ≤ ε₁ ∧ s₁ * ε₀ ≤ μ := by
    refine ⟨min ε₁ (μ / s₁), lt_min hε₁ (by positivity), min_le_left _ _, ?_⟩
    have := min_le_right ε₁ (μ / s₁)
    rw [le_div_iff₀ hs₁0] at this; linarith
  refine ⟨ε₀, hε₀, fun T₀ hT₀ A B A' B' hred hred' htr htr' c z hA0 hB0 hA'0 hB'0 hz hPz hzA hzB => ?_⟩
  have hε₀' : ε₀ ≤ 1 := hε₀1.trans hε1
  obtain ⟨bA, bB⟩ := htr.bound
  have hτ : ∀ t, 0 ≤ t → 0 < T₀ + t := fun t ht => by linarith
  set δA : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t => A t - A' t with hδA
  set δB : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t => B t - B' t with hδB
  set α : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t => (T₀ + t)⁻¹ • A t - (T₀ + t)⁻¹ • A' t with hα
  set β : ℝ → Matrix (Fin m) (Fin r) ℝ := fun t => (T₀ + t)⁻¹ • B t - (T₀ + t)⁻¹ • B' t with hβ
  have eA : ∀ t, 0 ≤ t → δA t = (T₀ + t) • α t := fun t ht => scaled_diff (hτ t ht) _ _
  have eB : ∀ t, 0 ≤ t → δB t = (T₀ + t) • β t := fun t ht => scaled_diff (hτ t ht) _ _
  set F := curveF s μ κ T₀ A B δA δB with hF
  set f : ℝ → ℝ := fun t => pairF s μ κ ((T₀ + t)⁻¹ • A t) ((T₀ + t)⁻¹ • B t) (α t) (β t) with hf
  have eF : ∀ t, 0 ≤ t → F t = (T₀ + t) ^ 2 * f t := fun t ht => curveF_eq (eA t ht) (eB t ht)
  -- absolute continuity
  have acA : ∀ i j, IsAC fun t => δA t i j := isAC_sub (hred.lipA.isAC hK₀) (hred'.lipA.isAC hK₀)
  have acB : ∀ i j, IsAC fun t => δB t i j := isAC_sub (hred.lipB.isAC hK₀) (hred'.lipB.isAC hK₀)
  have acwA := isAC_outP hs₁0.le hs₁ hK₀ hR hε₀' hT₀ hμ hred.lipB bB acA
  have acwB := isAC_outP hs₁0.le hs₁ hK₀ hR hε₀' hT₀ hμ hred.lipA bA acB
  have acD : ∀ i j, IsAC fun t => (δB t * Matrix.diagonal s) i j :=
    isAC_mul acB fun i j => IsAC.const _
  have acF : IsAC F := by
    have h1 := isAC_frob acwA acwA
    have h2 := isAC_frob acwB acwB
    have h3 := isAC_frob acA acD
    have h4 := h3.add ((IsAC.const (-κ)).mul (h1.add h2))
    have h5 : F = fun t => frob (δA t) (δB t * Matrix.diagonal s) + -κ * (frob (outP s μ T₀ B δA t) (outP s μ T₀ B δA t) +
      frob (outP s μ T₀ A δB t) (outP s μ T₀ A δB t)) := by funext t; rw [hF, curveF]; ring
    rw [h5]; exact h4
  -- the differential inequality
  have hode : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), nF (α t) ^ 2 + nF (β t) ^ 2 ≤ ρ ^ 2 → 0 < f t →
      ∃ F', HasDerivAt F F' t ∧ 3 * F t ≤ (T₀ + t) * F' := by
    obtain ⟨pL1, pR1⟩ := isAC_projectors hs₁0.le hs₁ hK₀ hR hε₀' hT₀ hμ hred.lipA bA
    obtain ⟨pL2, pR2⟩ := isAC_projectors hs₁0.le hs₁ hK₀ hR hε₀' hT₀ hμ hred.lipB bB
    filter_upwards [ae_pos, hred.deriv, hred'.deriv, ae_md pL1, ae_md pR1, ae_md pL2, ae_md pR2]
      with t ht d d' l1 r1 l2 r2 hu hft
    obtain ⟨c₁, hc₁, h1, h2⟩ := htr t ht.le
    obtain ⟨c₂, hc₂, h3, h4⟩ := htr' t ht.le
    have hinv : 0 < (T₀ + t)⁻¹ := inv_pos.2 (hτ t ht.le)
    have nA := lowState_ne hμ hs₁ hs₁0.le hε₀2 hc₁ h1 rfl
    have nB := lowState_ne hμ hs₁ hs₁0.le hε₀2 hc₁ h2 rfl
    have nA' := lowState_ne hμ hs₁ hs₁0.le hε₀2 hc₂ h3 rfl
    have nB' := lowState_ne hμ hs₁ hs₁0.le hε₀2 hc₂ h4 rfl
    have mA := (d.1 nB.2).sub (d'.1 nB'.2)
    have mB := (d.2 nA.2).sub (d'.2 nA'.2)
    obtain ⟨wA, mwA, bwA⟩ := outP_deriv hs₁0.le hs₁ hK₀ hR hε₀' hT₀ hμ hred.lipB bB ht (δ := δA) mA (eA t ht.le) l2 r2
    obtain ⟨wB, mwB, bwB⟩ := outP_deriv hs₁0.le hs₁ hK₀ hR hε₀' hT₀ hμ hred.lipA bA ht (δ := δB) mB (eB t ht.le) l1 r1
    refine ⟨_, curveF_deriv (δA := δA) (δB := δB) mA mB mwA mwB, ?_⟩
    have sc : ∀ X : Matrix (Fin m) (Fin r) ℝ, X * Matrix.diagonal s ≠ 0 →
        sdir p ((T₀ + t)⁻¹ • X * Matrix.diagonal s) = sdir p (X * Matrix.diagonal s) := fun X hX => by
      rw [mul_diag_smul, sdir_smul hp1 hinv hX]
    have key := (hstat _ _ _ _ c₁ c₂ hc₁ hc₂ (h1.trans hε₀1) (h2.trans hε₀1) (h3.trans hε₀1) (h4.trans hε₀1) hu hft).2
      _ _ wA wB rfl rfl (by rw [sc _ nB.2, sc _ nB'.2]; exact bwA) (by rw [sc _ nA.2, sc _ nA'.2]; exact bwB)
    rw [sc _ nB.2, sc _ nB'.2, sc _ nA.2, sc _ nA'.2] at key
    rw [eF t ht.le, outP_smul (eA t ht.le), outP_smul (eB t ht.le), eA t ht.le, eB t ht.le]
    simp only [Matrix.smul_mul, frob_smul_left, frob_smul_right]
    have h5 := mul_le_mul_of_nonneg_left key (sq_nonneg (T₀ + t))
    simp only [Matrix.smul_mul] at h5
    calc 3 * ((T₀ + t) ^ 2 * f t) = (T₀ + t) ^ 2 * (3 * f t) := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  -- the functional divided by the third power of the time
  set g : ℝ → ℝ := fun t => F t * ((T₀ + t) ^ 3)⁻¹ with hg
  have hgf : ∀ t, 0 ≤ t → g t = f t * (T₀ + t)⁻¹ := fun t ht => by
    have := (hτ t ht).ne'
    simp only [hg]; rw [eF t ht]; field_simp
  have acg : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval g 0 T := fun T hT => by
    have h1 : AbsolutelyContinuousOnInterval (fun t : ℝ => ((T₀ + t) ^ 3)⁻¹) 0 T := by
      have h2 := ac_comp (f := fun t : ℝ => t) (g := fun t : ℝ => ((T₀ + t) ^ 3)⁻¹) (c := 0) (d := T) hT
        (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)
        (ContDiffOn.inv (by fun_prop) fun t ht => (pow_pos (hτ t ht.1) 3).ne') (fun t ht => ht)
      exact h2
    exact (acF T hT).mul h1
  have hfc : ContinuousOn g (Ici 0) := by
    refine ContinuousOn.mul (IsAC.continuousOn_Ici acF) ?_
    exact ContinuousOn.inv₀ (by fun_prop) fun t ht => (pow_pos (hτ t ht) 3).ne'
  have huc : ContinuousOn (fun t => nF (α t) ^ 2 + nF (β t) ^ 2) (Ici 0) := by
    have q : ∀ {δ : ℝ → Matrix (Fin m) (Fin r) ℝ}, (∀ i j, IsAC fun t => δ t i j) →
        ContinuousOn (fun t => nF (δ t) ^ 2) (Ici 0) := fun {δ} h => by
      simp only [nF_sq]; exact IsAC.continuousOn_Ici (isAC_frob h h)
    have h1 : ContinuousOn (fun t => ((T₀ + t) ^ 2)⁻¹ * (nF (δA t) ^ 2 + nF (δB t) ^ 2)) (Ici 0) :=
      ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht => (pow_pos (hτ t ht) 2).ne') ((q acA).add (q acB))
    refine h1.congr fun t ht => ?_
    have h2 := (hτ t ht)
    have h3 := h2.ne'
    change _ = ((T₀ + t) ^ 2)⁻¹ * (nF (δA t) ^ 2 + nF (δB t) ^ 2)
    rw [eA t ht, eB t ht, nF_smul, nF_smul, abs_of_pos h2]
    field_simp
  -- the start
  have hT0 : 0 < T₀ := by linarith
  have e0 : T₀ + 0 = T₀ := add_zero _
  have hf0 : 0 < f 0 := by
    have h1 : α 0 = T₀⁻¹ • z := by simp only [hα]; rw [e0, ← smul_sub, hzA]
    have h2 : β 0 = T₀⁻¹ • z := by simp only [hβ]; rw [e0, ← smul_sub, hzB]
    simp only [hf]
    rw [h1, h2, e0]
    exact hstart _ _ c _ (hA0.trans (by linarith)) (hB0.trans (by linarith)) (smul_ne_zero (inv_pos.2 hT0).ne' hz)
      (by rw [Pp_smul, hPz])
  have hu0 : nF (α 0) ^ 2 + nF (β 0) ^ 2 ≤ (ρ / 2) ^ 2 := by
    have q : ∀ X Y : Matrix (Fin m) (Fin r) ℝ, nF (X - c) ≤ 2 * ε₀ → nF (Y - c) ≤ 2 * ε₀ → nF (X - Y) ^ 2 ≤ 16 * ε₁ ^ 2 :=
      fun X Y hX hY => by
      have h1 := nF_sub (X - c) (Y - c)
      rw [sub_sub_sub_cancel_right] at h1
      have h2 : nF (X - Y) ≤ 4 * ε₁ := by linarith
      have := pow_le_pow_left₀ (nF_nonneg _) h2 2
      linarith
    have h1 := q _ _ hA0 hA'0
    have h2 := q _ _ hB0 hB'0
    simp only [hα, hβ]; rw [e0]; linarith
  have hg0 : 0 < g 0 := by rw [hgf 0 le_rfl]; exact mul_pos hf0 (inv_pos.2 (hτ 0 le_rfl))
  -- the two bounds hold for all times
  have hall := bootstrap (κ := Bool) (φ := fun k t => if k then nF (α t) ^ 2 + nF (β t) ^ 2 - ρ ^ 2 else g 0 / 2 - g t)
    (by
      intro k
      cases k
      · simp only [Bool.false_eq_true, ite_false]; exact continuousOn_const.sub hfc
      · simp only [ite_true]; exact huc.sub continuousOn_const)
    (by
      intro t ht hprev
      have hp1 : ∀ σ ∈ Ico 0 t, nF (α σ) ^ 2 + nF (β σ) ^ 2 ≤ ρ ^ 2 := fun σ hσ => by
        have := hprev σ hσ true; simp only [ite_true] at this; linarith
      have hp2 : ∀ σ ∈ Ico 0 t, 0 < f σ := fun σ hσ => by
        have h1 := hprev σ hσ false
        simp only [Bool.false_eq_true, ite_false] at h1
        rw [hgf σ hσ.1] at h1
        have h2 : 0 < f σ * (T₀ + σ)⁻¹ := by linarith
        exact pos_of_mul_pos_left h2 (inv_pos.2 (hτ σ hσ.1)).le
      have h1 : g 0 ≤ g t := by
        refine ac_mono ht (acg t ht) ?_
        filter_upwards [ae_Ioo_of_ae hode le_rfl (b := t)] with σ hσ hσt
        obtain ⟨F', d1, d2⟩ := hσ hσt (hp1 σ ⟨hσt.1.le, hσt.2⟩) (hp2 σ ⟨hσt.1.le, hσt.2⟩)
        have h0 := hτ σ hσt.1.le
        have d3 : HasDerivAt (fun t : ℝ => (T₀ + t) ^ 3) (3 * (T₀ + σ) ^ 2) σ := by
          have := ((hasDerivAt_id σ).const_add T₀).pow 3
          refine this.congr_deriv ?_
          simp
        refine ⟨_, d1.mul (d3.inv (pow_pos h0 3).ne'), ?_⟩
        have h2 : F' * ((T₀ + σ) ^ 3)⁻¹ + F σ * (-(3 * (T₀ + σ) ^ 2) / ((T₀ + σ) ^ 3) ^ 2) =
            ((T₀ + σ) * F' - 3 * F σ) / (T₀ + σ) ^ 4 := by field_simp; ring
        rw [h2]
        exact div_nonneg (by linarith) (by positivity)
      have h2 : nF (α t) ^ 2 + nF (β t) ^ 2 ≤ ρ ^ 2 := by
        rcases ht.eq_or_lt with h0 | h0
        · rw [← h0]; refine hu0.trans ?_; nlinarith
        · have h3 : Tendsto (fun t => nF (α t) ^ 2 + nF (β t) ^ 2) (𝓝[Ico 0 t] t) (𝓝 (nF (α t) ^ 2 + nF (β t) ^ 2)) :=
            (huc t ht).mono_left (nhdsWithin_mono _ fun σ hσ => hσ.1)
          have : (𝓝[Ico 0 t] t).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h0.ne]
            exact ⟨ht, le_rfl⟩
          exact le_of_tendsto h3 (eventually_nhdsWithin_of_forall hp1)
      have h3 : 0 < f t := by
        have h4 : 0 < g t := hg0.trans_le h1
        rw [hgf t ht] at h4
        exact pos_of_mul_pos_left h4 (inv_pos.2 (hτ t ht)).le
      obtain ⟨c₁, hc₁, q1, q2⟩ := htr t ht
      obtain ⟨c₂, hc₂, q3, q4⟩ := htr' t ht
      have h4 := (hstat _ _ _ _ c₁ c₂ hc₁ hc₂ (q1.trans hε₀1) (q2.trans hε₀1) (q3.trans hε₀1) (q4.trans hε₀1) h2 h3).1
      intro k
      cases k
      · simp only [Bool.false_eq_true, ite_false]; linarith
      · simp only [ite_true]
        have h5 : nF (α t) ^ 2 + nF (β t) ^ 2 ≤ (ρ / 2) ^ 2 := h4
        nlinarith)
  -- contradiction for large times
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ 2 * (s₁ * ρ ^ 2) / g 0 ≤ T₀ + t :=
    ⟨max 0 (2 * (s₁ * ρ ^ 2) / g 0), le_max_left _ _, (le_max_right _ _).trans (le_add_of_nonneg_left hT0.le)⟩
  have h1 := hall t ht0 true
  have h2 := hall t ht0 false
  simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
  rw [hgf t ht0] at h2
  have h3 : f t ≤ s₁ * ρ ^ 2 := by
    have h4 := pair_pairing hs₁0 hs₁ (α t) (β t)
    have h5 : nF (α t) * nF (β t) ≤ ρ ^ 2 := by
      nlinarith [sq_nonneg (nF (α t) - nF (β t)), sq_nonneg (nF (α t)), sq_nonneg (nF (β t))]
    have h6 := mul_le_mul_of_nonneg_left h5 hs₁0.le
    have h7 : 0 ≤ κ * (nF (α t - Pp μ ((T₀ + t)⁻¹ • B t * Matrix.diagonal s) (α t)) ^ 2 +
      nF (β t - Pp μ ((T₀ + t)⁻¹ • A t * Matrix.diagonal s) (β t)) ^ 2) := by positivity
    simp only [hf]
    unfold pairF
    linarith
  have h8 := hτ t ht0
  rw [div_le_iff₀ hg0] at ht
  have h9 : f t * (T₀ + t)⁻¹ ≤ g 0 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h8]
    linarith
  linarith

end SchattenPDeepLinearCriticalExponents
