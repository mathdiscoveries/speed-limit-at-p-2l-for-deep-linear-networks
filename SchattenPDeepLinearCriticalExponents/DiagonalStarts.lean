/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.DiagRegion
public import SchattenPDeepLinearCriticalExponents.Unstable

/-!
# Diagonal starts for p < L

Theorem C4(iii) of the written proof, for `L ≥ 2` and `1 < p < L`: every mode wins on a nonempty
open set of diagonal starts, along solutions that stay diagonal, and its rank-one direction is not
stable in the space of all weights if its singular value is smaller than the largest one.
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

theorem width_of_frame {m : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) : r ≤ m := by
  have h1 := Matrix.rank_mul_le_right Qᵀ Q
  rw [hQ, Matrix.rank_one, Fintype.card_fin] at h1
  exact h1.trans ((Matrix.rank_le_card_height Q).trans (Fintype.card_fin m).le)

/-- The rank-one directions of Theorem C4(iii) as members of `K`. -/
theorem single_critical (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q)
    (j : Fin r) (hs : 0 < s j) :
    diagLayers Q (fun _ => Pi.single j 1) ∈ criticalSet p M ∧ align p M (diagLayers Q fun _ => Pi.single j 1) = s j := by
  set Q' : (k : Fin (L + 1)) → Matrix (Fin (h k)) (Fin 1) ℝ := fun k => fun a _ => Q k a j with hQ'
  have e1 : ∀ k, (Q' k)ᵀ * Q' k = 1 := by
    intro k; ext a b
    have h1 := congrFun (congrFun (hQ.1 k) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [Matrix.mul_apply, Subsingleton.elim a b, Matrix.one_apply_eq]
    exact h1
  have e2 : IsSingularFrame M (fun _ : Fin 1 => s j * (1 : ℝ) ^ ((p : ℝ) - L)) Q' := by
    refine ⟨e1, ?_, ?_⟩
    · ext a b
      have h1 := congrFun (congrFun hQ.2.1 a) j
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at h1
      rw [Matrix.mul_diagonal, Matrix.mul_apply, Real.one_rpow, mul_one]
      exact h1
    · ext a b
      have h1 := congrFun (congrFun hQ.2.2 a) j
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at h1
      rw [Matrix.mul_diagonal, Matrix.mul_apply, Real.one_rpow, mul_one]
      exact h1
  have e3 : diagLayers Q' (fun _ _ => (1 : ℝ)) = diagLayers Q fun _ => Pi.single j 1 := by
    funext l a b
    have h1 : ∀ (k : ℕ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (w : Fin L → Fin k → ℝ),
        diagLayers Q w l a b = ∑ i, Q l.succ a i * w l i * Q l.castSucc b i := fun k Q w => dec_apply _ _ _ _ _
    rw [h1, h1, Fin.sum_univ_one, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ hi; rw [Pi.single_eq_of_ne hi]; ring
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have := diag_critical hL hp (σ := fun _ : Fin 1 => (1 : ℝ)) (fun _ => one_pos) (by simp) hs e2
  rwa [e3] at this

/-- The failure of stability in Theorem C4(iii): the alignment rises at least to the next of its finitely
many values on `K`. -/
theorem not_stable_of_nearby (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hr : 0 < r) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) {V₀ : Layers h} (h1 : V₀ ∈ criticalSet p M)
    (h2 : align p M V₀ < jmax L p M) : ¬ IsStableDirection p M {V₀} := by
  intro hst
  have hL0 : 0 < L := by omega
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hf0 := ((mem_criticalSet_iff hL0 hp1).1 h1).1
  have hfin := finite_values (h := h) hL hp hr hM hw
  obtain ⟨m, hm1, hm2⟩ : ∃ m, align p M V₀ < m ∧ ∀ x ∈ align p M '' criticalSet (h := h) p M, align p M V₀ < x → m < x := by
    set F := (hfin.toFinset.filter fun x => align p M V₀ < x) with hF
    by_cases hne : F.Nonempty
    · refine ⟨(align p M V₀ + F.min' hne) / 2, ?_, fun x hx hx' => ?_⟩
      · have := (Finset.mem_filter.1 (F.min'_mem hne)).2; linarith
      · have h3 := F.min'_le x (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hx, hx'⟩)
        linarith
    · refine ⟨align p M V₀ + 1, by linarith, fun x hx hx' => ?_⟩
      exact absurd ⟨x, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hx, hx'⟩⟩ hne
  have hc := continuousAt_align hp0 hf0.ne'
  obtain ⟨O, hO1, hO2, hO3⟩ := mem_nhds_iff.1 (hc.eventually (Iio_mem_nhds hm1))
  obtain ⟨O', hO'1, hO'2, hO'3⟩ := hst O hO2 (singleton_subset_iff.2 hO3)
  have hN : O' ∩ {W : Layers h | 0 < frob M (net W)} ∈ 𝓝 V₀ :=
    inter_mem (hO'1.mem_nhds (hO'2 rfl)) ((isOpen_lt continuous_const (continuous_f M)).mem_nhds hf0)
  obtain ⟨V₁, hV1, -, hV3⟩ := exists_nearby hL hp hr hM hw h1 h2 _ hN
  obtain ⟨W, hW, hW0⟩ := exists_gflow hp1 M 0 V₁
  have hfW : 0 < frob M (net (W 0)) := by rw [hW0]; exact hV1.2
  obtain ⟨j, hj1, hj2⟩ := hW.exists_align_limit hL0 hp1 le_rfl hfW
  obtain ⟨φ, Z, -, hZ1, hZ2, -⟩ := hW.direction_limit hL0 hp1 le_rfl hfW hj1 (τ := fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop
  have hj3 : m < j := hm2 j ⟨Z, hZ1, hZ2⟩ (by rw [hW0] at hj2; linarith)
  have hj4 : j ≤ m := by
    refine le_of_tendsto hj1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h5 := hO1 (hO'3 W (earlyFlow_iff_gflow.2 hW) (by rw [hW0]; exact hV1.1) t ht)
    have h6 : align p M ((1 + t)⁻¹ • W t) < m := h5
    rw [align_smul hL0 hp0 M (by positivity)] at h6
    exact h6.le
  linarith

/-- The hypothesis on the derivatives in `region_flow`. -/
theorem region_rate (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : p < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q)
    (hs : ∀ i, 0 < s i) (j : Fin r) : ∃ (δ : ℝ) (B : ℝ → ℝ), 0 < δ ∧ δ ≤ 1 ∧ 3 / 4 ≤ B δ ∧
      (∀ e : ℝ, 0 < e → ∃ η₀ > 0, ∀ η, 0 ≤ η → η ≤ η₀ → 1 - e ≤ B η) ∧
      ∀ v : ℝ → Fin L → Fin r → ℝ, EarlyFlow p M (fun t => diagLayers Q (v t)) →
        (∀ l i, IsAC fun t => v t l i) ∧
        ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ η, 0 ≤ η → η ≤ δ → (∀ l, (1 + t) / 2 ≤ v t l j) →
          (∀ l i, i ≠ j → |v t l i| ≤ η * (1 + t)) → ∀ l, (∀ i, i ≠ j → |deriv (fun τ => v τ l i) t| ≤ η / 2) ∧
            B η ≤ deriv (fun τ => v τ l j) t ∧ deriv (fun τ => v τ l j) t ≤ 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hC : 0 ≤ (∑ i, s i) / s j := div_nonneg (Finset.sum_nonneg fun i _ => (hs i).le) (hs j).le
  obtain ⟨δ, B, h1, h2, h3, h4, h5⟩ := region_constants (n := L - 1) hp' (by
    have : (p : ℝ) < L := by exact_mod_cast hpL
    rw [Nat.cast_sub (by omega)]; push_cast; linarith) _ hC r
  refine ⟨δ, B, h1, h2, (h4 δ h1.le le_rfl).2, h5, fun v hv => ?_⟩
  obtain ⟨h6, h7⟩ := diag_ode hL hp hQ hv
  refine ⟨h6, ?_⟩
  filter_upwards [h7, ae_restrict_mem measurableSet_Ici] with t ⟨v', h8, h9⟩ ht η hη0 hηδ hj hi l
  have ht0 : (0 : ℝ) < 1 + t := by linarith [mem_Ici.1 ht]
  obtain ⟨h10, h11⟩ := region_ratio hs ht0 hη0 hj hi l
  have hne : dgr s (v t) l ≠ 0 := fun h0 => h10.ne' (congrFun h0 j)
  obtain ⟨h12, h13, h14⟩ := dominant_entry hp' h10 (mul_nonneg hC (by positivity)) h11
  refine ⟨fun i hij => ?_, ?_, ?_⟩
  · rw [(h8 l i).deriv, h9 l hne]
    exact (h12 i hij).trans (h4 η hη0 hηδ).1
  · rw [(h8 l j).deriv, h9 l hne, ← h3 η hη0]
    exact h13
  · rw [(h8 l j).deriv, h9 l hne]
    exact h14

/-- **Theorem C4(iii), every mode can win for `p < L`.** Let `L ≥ 2`, `1 < p < L` and let `j` be any
mode. There is a nonempty open set of diagonal starts `Q_l diag(w_l) Q_{l-1}ᵀ`, with layer norms strictly
below one and vectors `w_l` that may differ from layer to layer, from each of which some solution of the early flow stays diagonal, and
along every solution from it that stays diagonal, `W(t) / t` converges to the rank-one direction `q_{l,j}
q_{l-1,j}ᵀ` of mode `j`. In the space of all weights this direction is not stable if `s_j < s_1`. -/
theorem modes_diagonal_starts {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : 1 < p) (hpL : p < L) (j : Fin r) :
    (∃ D : Set (Fin L → Fin r → ℝ), IsOpen D ∧ D.Nonempty ∧ ∀ w ∈ D,
      (∀ l, schatten p (Matrix.of (diagLayers Q w l)) < 1) ∧
      (∃ v : ℝ → Fin L → Fin r → ℝ, EarlyFlow p M (fun t => diagLayers Q (v t)) ∧ v 0 = w) ∧
      ∀ v : ℝ → Fin L → Fin r → ℝ, EarlyFlow p M (fun t => diagLayers Q (v t)) → v 0 = w →
        Tendsto (fun t => t⁻¹ • diagLayers Q (v t)) atTop
          (𝓝 (diagLayers Q fun _ => Pi.single j 1))) ∧
    (s j < s ⟨0, hr⟩ → ¬ IsStableDirection p M {diagLayers Q fun _ => Pi.single j 1}) := by
  have hF := frame_of_aligned hM hQ
  have hs := hM.2.2.2.1
  refine ⟨?_, fun hj => ?_⟩
  · obtain ⟨δ, B, h1, h2, h3, h4, h5⟩ := region_rate hL hp hpL hF hs j
    have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp)).ne'
    refine ⟨{w | ∀ l, ((1 / 2 < w l j ∧ w l j < 1) ∧ ∀ i, i ≠ j → |w l i| < δ) ∧
      schatten p (lay (diagLayers Q w) l) < 1}, ?_, ?_, ?_⟩
    · simp only [ofPred_forall, ofPred_and]
      refine isOpen_iInter_of_finite fun l => IsOpen.inter
        (IsOpen.inter (IsOpen.inter ?_ ?_) (isOpen_iInter_of_finite fun i =>
          isOpen_iInter_of_finite fun _ => ?_)) ?_
      · exact isOpen_lt continuous_const (by fun_prop)
      · exact isOpen_lt (by fun_prop) continuous_const
      · exact isOpen_lt (by fun_prop) continuous_const
      · exact isOpen_lt ((continuous_schatten_lay hp0 l).comp
          (diagLin Q).continuous_of_finiteDimensional) continuous_const
    · refine ⟨fun _ => Pi.single j (3 / 4), fun l => ⟨⟨?_, fun i hi => ?_⟩, ?_⟩⟩
      · simp only [Pi.single_eq_same]; norm_num
      · simp only [Pi.single_eq_of_ne hi, abs_zero]; exact h1
      · have hpr := ENNReal.toReal_pos hp0 ENNReal.coe_ne_top
        rw [lay_diagLayers, schatten_dec_abs hp0 ENNReal.coe_ne_top (hQ.1 _) (hQ.1 _),
          Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
            ← Real.rpow_mul (by norm_num), mul_one_div_cancel hpr.ne', Real.rpow_one]
          norm_num
        · intro i _ hi
          rw [Pi.single_eq_of_ne hi, abs_zero, Real.zero_rpow hpr.ne']
        · simp
    · intro w hw
      refine ⟨fun l => (hw l).2, exists_diag hL hp hF w, fun v hv hv0 => ?_⟩
      obtain ⟨h6, h7⟩ := h5 v hv
      have h8 := region_flow h1 h2 h3 h4 h6 h7 (by rw [hv0]; exact fun l => (hw l).1.1) (by rw [hv0]; exact fun l => (hw l).1.2)
      have h9 : Tendsto (fun t => t⁻¹ • v t) atTop (𝓝 fun _ => Pi.single j 1) :=
        tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun i => h8 l i
      have h10 := ((diagLin Q).continuous_of_finiteDimensional.tendsto _).comp h9
      refine h10.congr fun t => ?_
      change diagLin Q (t⁻¹ • v t) = _
      rw [map_smul]; rfl
  · obtain ⟨h1, h2⟩ := single_critical hL hp hF j (hs j)
    refine not_stable_of_nearby hL hp hr hM (fun k => width_of_frame (hQ.1 k)) h1 ?_
    have e : jmax L p M = s ⟨0, hr⟩ := by rw [jmax, ite_eq_right (not_lt.2 hpL.le), hM.sval_eq, dite_eq_left hr]
    rw [h2, e]; exact hj

end

end SchattenPDeepLinearCriticalExponents
