/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.AlignMax

/-!
# Stability of the maximising part of K, and its products

Parts of Theorem C2 of the written proof, for `L ≥ 2`, `1 < p < ∞`, a target of rank `r ≥ 1` and
widths at least `r`: the alignment takes finitely many values on `K`, the maximising part of `K` is
asymptotically stable for the direction of the early flow, and the products of its members are
determined up to scale if `p > L`, and have rank one if `p < L`, or if `p = L` and the largest
singular value is simple.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

theorem align_smul (hL : 0 < L) {p : ℝ≥0∞} (hp : p ≠ 0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {a : ℝ}
    (ha : 0 < a) (W : Layers h) : align p M (a • W) = align p M W := by
  rw [align, align, net_smul, frob_smul_right]
  have h7 : ∏ l, schatten p (Matrix.of ((a • W) l)) = a ^ L * ∏ l, schatten p (Matrix.of (W l)) := by
    have : ∀ l, schatten p (Matrix.of ((a • W) l)) = a * schatten p (Matrix.of (W l)) := fun l =>
      schatten_smul hp ha.le (Matrix.of (W l))
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h7, mul_div_mul_left _ _ (by positivity)]

/-- The finiteness of the critical values in the proof of Theorem C2. -/
theorem finite_values (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    (align p M '' criticalSet (h := h) p M).Finite := by
  by_cases hpL : p = L
  · have h1 := critical_set_description_at_depth hL hr M U s V hM hw p hpL
    refine (Set.finite_range s).subset ?_
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨k, i, Q, σ, -, -, hQ, hσ, hs, rfl⟩ := (h1.1 W).1 hW
    exact ⟨i, (h1.2 k i Q σ hQ hσ hs).symm⟩
  · have h1 := critical_set_description hL hr M U s V hM hw p hp hpL
    refine (Set.finite_range fun x : (Σ k : Fin (r + 1), (Fin k ↪ Fin r)) =>
      (∑ i, s (x.2 i) ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p)).subset ?_
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨k, e, Q, hk, hkr, hQ, rfl⟩ := (h1.1 W).1 hW
    exact ⟨⟨⟨k, by omega⟩, e⟩, (h1.2 k e Q hk hQ).symm⟩

/-- The gap in the proof of Theorem C2. -/
theorem exists_gap (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    ∃ g, 0 ≤ g ∧ g < jmax L p M ∧ ∀ W ∈ criticalSet (h := h) p M, g < align p M W → align p M W = jmax L p M := by
  have hj := jmax_pos (h := h) hL hp hr hM hw
  set F : Set ℝ := insert 0 ((align p M '' criticalSet (h := h) p M) ∩ {x | x < jmax L p M}) with hF
  have hfin : F.Finite := ((finite_values hL hp hr hM hw).subset Set.inter_subset_left).insert 0
  obtain ⟨g, hg, hmax⟩ := Set.exists_max_image F id hfin ⟨0, Set.mem_insert _ _⟩
  refine ⟨g, hmax 0 (Set.mem_insert _ _), ?_, fun W hW hlt => ?_⟩
  · rcases hg with rfl | hg
    · exact hj
    · exact hg.2
  · refine le_antisymm (align_le_jmax (by omega) hp M W) ?_
    by_contra hcon
    exact absurd (hmax _ (Set.mem_insert_of_mem _ ⟨⟨W, hW, rfl⟩, not_le.1 hcon⟩)) (not_le.2 hlt)

/-- Convergence to the maximising part of `K` in Theorem C2. -/
theorem GFlow.tendsto_jmax (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {g : ℝ} (hg0 : 0 ≤ g) (hg : ∀ V ∈ criticalSet (h := h) p M, g < align p M V → align p M V = jmax L p M)
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hf : 0 < frob M (net (W t₁)))
    (hgt : g < align p M (W t₁)) :
    Tendsto (fun t => align p M (W t)) atTop (𝓝 (jmax L p M)) ∧
      Approaches (fun t => t⁻¹ • W t) {V | V ∈ criticalSet p M ∧ align p M V = jmax L p M} := by
  obtain ⟨j, hj, hle⟩ := hW.exists_align_limit hL (coe_gt hp) ht₁ hf
  obtain ⟨φ, V, -, h1, h2, -⟩ := hW.direction_limit hL (coe_gt hp) ht₁ hf hj tendsto_natCast_atTop_atTop
  have h3 := hg V h1 (by rw [h2]; linarith)
  rw [h2] at h3
  rw [h3] at hj
  exact ⟨hj, hW.approaches hL (coe_gt hp) ht₁ hf hj⟩

/-- The compactness step in the stability part of Theorem C2. -/
theorem near_max (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hj : 0 < jmax L p M) {O : Set (Layers h)} (hO : IsOpen O)
    (hS : {Z : Layers h | Z ∈ criticalSet p M ∧ align p M Z = jmax L p M} ⊆ O) :
    ∃ η > (0 : ℝ), ∀ Z : Layers h, (∀ l, schatten p (lay Z l) ≤ 1 + η) → jmax L p M - η ≤ frob M (net Z) → Z ∈ O := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp)).ne'
  by_contra! hcon
  have h1 : ∀ n : ℕ, ∃ Z : Layers h, (∀ l, schatten p (lay Z l) ≤ 1 + 1 / ((n : ℝ) + 1)) ∧
      jmax L p M - 1 / ((n : ℝ) + 1) ≤ frob M (net Z) ∧ Z ∉ O := fun n => hcon _ (by positivity)
  choose Z h2 h3 h4 using h1
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : ∀ n, Z n ∈ Metric.closedBall (0 : Layers h) (layBound h * 2) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine norm_le_of_schatten hp0 zero_le_two fun l => (h2 n l).trans ?_
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  obtain ⟨Y, -, φ, hφ, hY⟩ := (isCompact_closedBall (0 : Layers h) (layBound h * 2)).tendsto_subseq hb
  have hlim' := hlim.comp hφ.tendsto_atTop
  have h5 : Y ∈ {Z : Layers h | Z ∈ criticalSet p M ∧ align p M Z = jmax L p M} := by
    refine (max_iff hL hp hj).2 ⟨fun l => ?_, ?_⟩
    · have h6 := ((continuous_schatten_lay (h := h) hp0 l).tendsto Y).comp hY
      have h7 : Tendsto (fun n => 1 + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hlim'
      rw [add_zero] at h7
      exact le_of_tendsto_of_tendsto h6 h7 (Eventually.of_forall fun n => h2 (φ n) l)
    · have h6 := ((continuous_f M).tendsto Y).comp hY
      have h7 : Tendsto (fun n => jmax L p M - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (jmax L p M - 0)) :=
        tendsto_const_nhds.sub hlim'
      rw [sub_zero] at h7
      exact le_of_tendsto_of_tendsto h7 h6 (Eventually.of_forall fun n => h3 (φ n))
  obtain ⟨n, hn⟩ := (hY.eventually (hO.mem_nhds (hS h5))).exists
  exact h4 _ hn

theorem isStable_max (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hj : 0 < jmax L p M) :
    IsStableDirection p M {Z : Layers h | Z ∈ criticalSet p M ∧ align p M Z = jmax L p M} := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  intro O hO hS
  obtain ⟨η, hη, hnear⟩ := near_max hL hp hj hO hS
  set U₁ : Set (Layers h) := {x | 0 < frob M (net x)}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (continuous_f M)
  set F : Layers h → ℝ := fun x => align p M x * ∏ l, min 1 (schatten p (lay x l))
  have hF : ContinuousOn F U₁ := fun x hx =>
    ((continuousAt_align hp0 (LT.lt.ne' (show 0 < frob M (net x) from hx))).mul
      (continuous_finsetProd _ fun l _ =>
        continuous_const.min (continuous_schatten_lay hp0 l)).continuousAt).continuousWithinAt
  have hopen1 : IsOpen (U₁ ∩ F ⁻¹' Ioi (jmax L p M - η)) := hF.isOpen_inter_preimage hU₁ isOpen_Ioi
  have hopen2 : IsOpen (⋂ l, {x : Layers h | schatten p (lay x l) < 1 + η}) :=
    isOpen_iInter_of_finite fun l => isOpen_lt (continuous_schatten_lay hp0 l) continuous_const
  refine ⟨_, hopen1.inter hopen2, ?_, ?_⟩
  · rintro V ⟨h1, h2⟩
    have h3 := criticalSet_schatten hL hp1 h1
    refine ⟨⟨((mem_criticalSet_iff hL hp1).1 h1).1, ?_⟩, Set.mem_iInter.2 fun l => ?_⟩
    · change jmax L p M - η < align p M V * ∏ l, min 1 (schatten p (lay V l))
      simp only [h3, min_self, Finset.prod_const_one, mul_one, h2]; linarith
    · change schatten p (lay V l) < 1 + η
      rw [h3]; linarith
  · rintro W hW ⟨⟨h1, h2⟩, h3⟩ t ht
    have hG := earlyFlow_iff_gflow.1 hW
    have h1' : 0 < frob M (net (W 0)) := h1
    have h2' : jmax L p M - η < align p M (W 0) * ∏ l, min 1 (schatten p (lay (W 0) l)) := h2
    have h3' : ∀ l, schatten p (lay (W 0) l) < 1 + η := fun l => Set.mem_iInter.1 h3 l
    have ht1 : 0 < 1 + t := by linarith
    have hJ0 : 0 ≤ align p M (W 0) := div_nonneg h1'.le (Finset.prod_nonneg fun _ _ => schatten_nonneg _ _)
    refine hnear _ (fun l => ?_) ?_
    · have e : schatten p (lay ((1 + t)⁻¹ • W t) l) = (1 + t)⁻¹ * schatten p (lay (W t) l) :=
        schatten_smul hp0 (inv_pos.2 ht1).le (lay (W t) l)
      rw [e, inv_mul_le_iff₀ ht1]
      have h4 := (hG.speed hp1).schatten_le hp1 le_rfl ht l
      have h5 := h3' l
      nlinarith
    · rw [net_smul, frob_smul_right]
      have h4 := hG.ratio_le hp1 le_rfl ht h1'
      have h5 : (1 + t)⁻¹ ^ L * growthBound p W 0 t = ∏ l, ((1 + t)⁻¹ * (t - 0 + schatten p (lay (W 0) l))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
      have h6 : ∏ l, min 1 (schatten p (lay (W 0) l)) ≤ (1 + t)⁻¹ ^ L * growthBound p W 0 t := by
        rw [h5]
        refine Finset.prod_le_prod₀ (fun l _ => le_min zero_le_one (schatten_nonneg _ _)) fun l _ => ?_
        rw [inv_mul_eq_div, le_div_iff₀ ht1, sub_zero]
        have h7 := min_le_left 1 (schatten p (lay (W 0) l))
        have h8 := min_le_right 1 (schatten p (lay (W 0) l))
        nlinarith
      calc jmax L p M - η ≤ align p M (W 0) * ∏ l, min 1 (schatten p (lay (W 0) l)) := h2'.le
        _ ≤ align p M (W 0) * ((1 + t)⁻¹ ^ L * growthBound p W 0 t) := mul_le_mul_of_nonneg_left h6 hJ0
        _ = (1 + t)⁻¹ ^ L * (align p M (W 0) * growthBound p W 0 t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

theorem isAsymptoticallyStable_max (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    IsAsymptoticallyStableDirection (h := h) p M (maxCriticalSet p M) := by
  have hL0 : 0 < L := by omega
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hj := jmax_pos (h := h) hL hp hr hM hw
  rw [maxCriticalSet_eq (h := h) hL hp hr hM hw]
  refine ⟨isStable_max hL0 hp hj, ?_⟩
  obtain ⟨g, hg0, hg1, hg2⟩ := exists_gap (h := h) hL hp hr hM hw
  set U₁ : Set (Layers h) := {x | 0 < frob M (net x)}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (continuous_f M)
  have hF : ContinuousOn (align p M) U₁ := fun x hx =>
    (continuousAt_align hp0 (LT.lt.ne' (show 0 < frob M (net x) from hx))).continuousWithinAt
  refine ⟨U₁ ∩ align p M ⁻¹' Ioi g, hF.isOpen_inter_preimage hU₁ isOpen_Ioi, ?_, ?_⟩
  · rintro V ⟨h1, h2⟩
    exact ⟨((mem_criticalSet_iff hL0 hp1).1 h1).1, show g < align p M V by rw [h2]; exact hg1⟩
  · rintro W hW ⟨h1, h2⟩
    exact ((earlyFlow_iff_gflow.1 hW).tendsto_jmax hL0 hp hg0 hg2 le_rfl h1 h2).2

theorem sdir_div_nat (hL : 0 < L) {p : ℝ≥0} (hpL : L < p) (hr : 0 < r) {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) :
    ∃ c : ℝ, 0 < c ∧ sdir (p / (L : ℝ≥0∞)) M = c • dec U (fun i => s i ^ ((L : ℝ) / (p - L))) V := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpl : (L : ℝ) < p := by exact_mod_cast hpL
  have hs := hM.2.2.2.1
  have h2 : (p : ℝ) - L ≠ 0 := by linarith
  have e1 : 1 / ((p : ℝ) / L - 1) = L / (p - L) := by field_simp
  have hS : 0 < ∑ i : Fin n, sval M i ^ ((p : ℝ) / L / (p / L - 1)) := by
    rw [show M = dec U s V from hM.2.2.2.2, sum_sval_dec hM.1 hM.2.1 (fun i => (hs i).le)
      (fun x => x ^ ((p : ℝ) / L / (p / L - 1))) (Real.zero_rpow (div_ne_zero (div_ne_zero (by linarith) hLr.ne') (by
        rw [sub_ne_zero, ne_eq, div_eq_one_iff_eq hLr.ne']; exact hpl.ne')))]
    exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hs i) _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  refine ⟨((∑ i : Fin n, sval M i ^ ((p : ℝ) / L / (p / L - 1))) ^ (1 / ((p : ℝ) / L)))⁻¹,
    inv_pos.2 (Real.rpow_pos_of_pos hS _), ?_⟩
  rw [sdir, ite_eq_right (ENNReal.div_ne_top ENNReal.coe_ne_top (by exact_mod_cast hL.ne')), toReal_div_nat]
  change ((∑ i : Fin n, sval M i ^ ((p : ℝ) / L / (p / L - 1))) ^ (1 / ((p : ℝ) / L)))⁻¹ •
    sfun (fun x => x ^ (1 / ((p : ℝ) / L - 1))) M = _
  rw [e1]
  congr 1
  conv_lhs => rw [show M = dec U s V from hM.2.2.2.2]
  exact sfun_dec hM.1 hM.2.1 (fun i => (hs i).le) (f := fun x : ℝ => x ^ ((L : ℝ) / (p - L)))
    (Real.zero_rpow (div_ne_zero hLr.ne' h2))

/-- The products of the maximisers in Theorem C2. -/
theorem net_of_max (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : L < p) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    ∃ c : ℝ, 0 < c ∧ ∀ W ∈ maxCriticalSet (h := h) p M,
      net W = c • dec U (fun i => s i ^ ((L : ℝ) / (p - L))) V := by
  have hL0 : 0 < L := by omega
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp)).ne'
  obtain ⟨c, hc, hsd⟩ := sdir_div_nat hL0 hpL hr hM
  refine ⟨c, hc, fun W hW => ?_⟩
  rw [maxCriticalSet_eq (h := h) hL hp hr hM hw] at hW
  obtain ⟨h1, h2⟩ := (max_iff hL0 hp (jmax_pos (h := h) hL hp hr hM hw)).1 hW
  have hM0 : M ≠ 0 := by
    intro h0
    have := hM.sval_eq 0
    rw [h0, sval_zero_matrix, dite_eq_left hr] at this
    exact (hM.2.2.2.1 ⟨0, hr⟩).ne this
  rw [← hsd]
  refine eq_sdir (one_lt_div_nat hL0 hpL) (ENNReal.div_ne_top ENNReal.coe_ne_top (by exact_mod_cast hL0.ne')) hM0 ?_ ?_
  · exact (schatten_net_le hL0 hp0 W).trans (Finset.prod_le_one₀ (fun _ _ => schatten_nonneg _ _) fun l _ => h1 l)
  · rw [dnorm_div_nat hL0 hpL]
    rwa [jmax, ite_eq_left hpL] at h2

/-- Transfers the approach of the weights to the products. -/
theorem Approaches.tendsto {X : Type*} [TopologicalSpace X] {γ : ℝ → Layers h} {S : Set (Layers h)}
    (hγ : Approaches γ S) {g : Layers h → X} {x : X} (hg : ∀ V ∈ S, ContinuousAt g V ∧ g V = x) :
    Tendsto (fun t => g (γ t)) atTop (𝓝 x) := by
  intro N hN
  obtain ⟨N', h1, h2, h3⟩ := mem_nhds_iff.1 hN
  have h4 : S ⊆ interior (g ⁻¹' N') := fun V hV => by
    rw [mem_interior_iff_mem_nhds]
    exact (hg V hV).1 (h2.mem_nhds (by rw [(hg V hV).2]; exact h3))
  have h5 : ∀ᶠ t in atTop, g (γ t) ∈ N := by
    filter_upwards [hγ _ isOpen_interior h4] with t ht
    exact h1 (interior_subset (s := g ⁻¹' N') ht)
  exact h5

theorem normalize_smul {m n : ℕ} {c : ℝ} (hc : 0 < c) (A : Matrix (Fin m) (Fin n) ℝ) :
    (schatten 2 (c • A))⁻¹ • (c • A) = (schatten 2 A)⁻¹ • A := by
  rw [schatten_smul (by norm_num) hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

end

/-- **Theorem C2, the maximisers.** Let `L ≥ 2`, `1 < p < ∞`, and let all widths be at least `r = rank M
≥ 1`. For `p > L` every member of the maximising part of `K` has a product of rank `r`, equal up to a
positive factor to `U diag(s_i ^ (L/(p-L))) Vᵀ`, and along every solution of the early flow whose
direction approaches the maximising part (equivalently, whose alignment tends to its maximum),
`P / ‖P‖_F` tends to `U diag(s_i ^ (L/(p-L))) Vᵀ` divided by
its Frobenius norm. For `p < L`, and for `p = L` if the largest singular value is simple, the product of
every member of the maximising part has rank one. The layers have a common chain of one-column
frames with coefficient one, the alignment is `s_1`, and the product is `u vᵀ` for unit vectors with
`M v = s_1 u` and
`Mᵀ u = s_1 v`. -/
theorem maximiser_products {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : 1 < p) :
    (L < p → ∀ N : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ,
      N = U * Matrix.diagonal (fun i => s i ^ ((L : ℝ) / (p - L))) * Vᵀ →
        (∀ W ∈ maxCriticalSet (h := h) p M, (net W).rank = r ∧
          (schatten 2 (net W))⁻¹ • net W = (schatten 2 N)⁻¹ • N) ∧
        ∀ W : ℝ → Layers h, EarlyFlow p M W →
          (Approaches (fun t => t⁻¹ • W t) (maxCriticalSet p M) ↔
            Tendsto (fun t => align p M (W t)) atTop (𝓝 (alignMax L p M))) ∧
          (Approaches (fun t => t⁻¹ • W t) (maxCriticalSet p M) →
            Tendsto (fun t => (schatten 2 (net (W t)))⁻¹ • net (W t)) atTop (𝓝 ((schatten 2 N)⁻¹ • N)))) ∧
    ((p < L ∨ (p = L ∧ ∀ i : Fin r, i ≠ ⟨0, hr⟩ → s i < s ⟨0, hr⟩)) →
      ∀ W ∈ maxCriticalSet (h := h) p M, (net W).rank = 1 ∧ align p M W = s ⟨0, hr⟩ ∧
        (∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin 1) ℝ,
          (∀ j, (Q j)ᵀ * Q j = 1) ∧ W = diagLayers Q (fun _ _ => 1)) ∧
        ∃ (u : Fin (h (Fin.last L)) → ℝ) (v : Fin (h 0) → ℝ), u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧
          M *ᵥ v = s ⟨0, hr⟩ • u ∧ Mᵀ *ᵥ u = s ⟨0, hr⟩ • v ∧ net W = Matrix.vecMulVec u v) := by
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hp1 := coe_gt hp
  have hpp : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hs := hM.2.2.2.1
  constructor
  · intro hpL N hN
    obtain ⟨c, hc, hnet⟩ := net_of_max (h := h) hL hp hpL hr hM hw
    have hN' : N = dec U (fun i => s i ^ ((L : ℝ) / (p - L))) V := hN
    rw [← hN'] at hnet
    have hrk : ∀ c : ℝ, 0 < c → (c • N).rank = r := fun c hc => by
      rw [hN', ← dec_smul]
      exact rank_dec hM.1 hM.2.1 fun i => (mul_pos hc (Real.rpow_pos_of_pos (hs i) _)).ne'
    have hN0 : N ≠ 0 := by
      intro h0
      have := hrk 1 one_pos
      rw [h0, smul_zero, Matrix.rank_zero] at this
      omega
    refine ⟨fun W hW => ⟨by rw [hnet W hW, hrk c hc], by rw [hnet W hW, normalize_smul hc]⟩, fun W hW => ⟨?_, fun happ => ?_⟩⟩
    · rw [maxCriticalSet_eq hL hp hr hM hw, ← show jmax L p M = alignMax L p M by rw [jmax, ite_eq_left hpL]]
      have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
      constructor
      · intro happ
        have hlim := happ.tendsto (g := align p M) (x := jmax L p M) fun V hV =>
          ⟨continuousAt_align hp0 ((mem_criticalSet_iff hL0 hp1).1 hV.1).1.ne', hV.2⟩
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact align_smul hL0 hp0 M (inv_pos.2 ht) _
      · intro hlim
        obtain ⟨t, ht, hpos⟩ := ((eventually_gt_atTop (0 : ℝ)).and
          (hlim.eventually (lt_mem_nhds (jmax_pos (h := h) hL hp hr hM hw)))).exists
        have hf : 0 < frob M (net (W t)) := by
          by_contra! hn
          exact (not_lt_of_ge (show align p M (W t) ≤ 0 from
            div_nonpos_of_nonpos_of_nonneg hn (Finset.prod_nonneg fun _ _ => schatten_nonneg _ _))) hpos
        exact (earlyFlow_iff_gflow.1 hW).approaches hL0 hp1 ht.le hf hlim
    have h1 := happ.tendsto (g := fun V : Layers h => (schatten 2 (net V))⁻¹ • net V) (x := (schatten 2 N)⁻¹ • N)
      fun V hV => ⟨?_, by simp only [hnet V hV]; exact normalize_smul hc N⟩
    · refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [net_smul, normalize_smul (by positivity)]
    · have h2 : net V ≠ 0 := by rw [hnet V hV]; exact smul_ne_zero hc.ne' hN0
      have h3 : ContinuousAt (fun V : Layers h => schatten 2 (net V)) V := by
        have := (continuous_schatten (m := h (Fin.last L)) (n := h 0) (p := 2) (by norm_num)).comp (continuous_net (h := h))
        exact this.continuousAt
      exact (h3.inv₀ (schatten_pos (by norm_num) h2).ne').smul continuous_net.continuousAt
  · intro hcase W hW
    have hpL : p ≤ L := hcase.elim (fun h => h.le) fun h => h.1.le
    have hm := (alignment_maximum hL hr M U s V hM hw p hp).1 hpL
    rw [hm.2.2] at hW
    obtain ⟨k, σ, Q, hk, hσ, hsum, hWQ, hQ⟩ := critical_diag hL0 hp hW.1
    have hf : frob M (net W) = s ⟨0, hr⟩ := by rw [← criticalSet_align hL0 hp1 hW.1, hW.2]
    rw [hf] at hQ
    have hs1 := hs ⟨0, hr⟩
    obtain ⟨e, he⟩ := frame_index hM (fun i => mul_pos hs1 (Real.rpow_pos_of_pos (hσ i) _)) hQ
    have hk1 : k = 1 := by
      rcases hcase with hlt | ⟨heq, hsimple⟩
      · have hlt' : (p : ℝ) - L < 0 := by have : (p : ℝ) < L := by exact_mod_cast hlt
                                          linarith
        have h1 : ∀ i, 1 ≤ σ i ^ (p : ℝ) := fun i => by
          have h2 : s (e i) ≤ s ⟨0, hr⟩ := hM.2.2.1 (Fin.mk_le_mk.2 (Nat.zero_le _))
          rw [he] at h2
          have h3 : σ i ^ ((p : ℝ) - L) ≤ 1 := by
            by_contra hcon
            push Not at hcon
            nlinarith
          have h4 : 1 ≤ σ i := by
            by_contra hcon
            push Not at hcon
            exact absurd h3 (not_le.2 (Real.one_lt_rpow_of_pos_of_lt_one_of_neg (hσ i) hcon hlt'))
          exact Real.one_le_rpow h4 hpp.le
        have h2 := Finset.card_nsmul_le_sum Finset.univ (fun i => σ i ^ (p : ℝ)) 1 fun i _ => h1 i
        rw [hsum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
        have : k ≤ 1 := by exact_mod_cast h2
        omega
      · have hz : (p : ℝ) - L = 0 := by rw [heq]; simp
        have h1 : ∀ i, e i = ⟨0, hr⟩ := fun i => by
          by_contra hne
          have h2 := hsimple _ hne
          rw [he, hz, Real.rpow_zero, mul_one] at h2
          exact lt_irrefl _ h2
        have : Fintype.card (Fin k) ≤ 1 := Fintype.card_le_one_iff_subsingleton.2
          ⟨fun a b => e.injective ((h1 a).trans (h1 b).symm)⟩
        rw [Fintype.card_fin] at this
        omega
    subst hk1
    have hσ1 : σ 0 = 1 := by
      rw [Fin.sum_univ_one] at hsum
      exact (Real.rpow_left_inj (hσ 0).le zero_le_one hpp.ne').1 (by rw [hsum, Real.one_rpow])
    have hd : (fun i : Fin 1 => s ⟨0, hr⟩ * σ i ^ ((p : ℝ) - L)) = fun _ => s ⟨0, hr⟩ := by
      ext i; rw [Subsingleton.elim i 0, hσ1, Real.one_rpow, mul_one]
    rw [hd] at hQ
    have hnet : net W = Matrix.vecMulVec (fun a => Q (Fin.last L) a 0) (fun b => Q 0 b 0) := by
      rw [hWQ, net_diag hL0 hQ.1]
      ext a b
      rw [dec, Matrix.mul_apply]
      simp [Matrix.mul_diagonal, Matrix.vecMulVec_apply, hσ1]
    have hunit : ∀ j, (fun a => Q j a 0) ⬝ᵥ (fun a => Q j a 0) = 1 := fun j => by
      have := congrFun (congrFun (hQ.1 j) 0) 0
      rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have hσeq : σ = fun _ => 1 := funext fun i => by rw [Subsingleton.elim i 0, hσ1]
    refine ⟨?_, hW.2, ⟨Q, hQ.1, by rw [hWQ, hσeq]⟩, fun a => Q (Fin.last L) a 0, fun b => Q 0 b 0, hunit _, hunit _, ?_, ?_, hnet⟩
    · rw [hWQ, net_diag hL0 hQ.1]
      exact rank_dec (hQ.1 _) (hQ.1 _) fun i => (Finset.prod_pos fun _ _ => hσ i).ne'
    · ext a
      have := congrFun (congrFun hQ.2.1 a) 0
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact this
    · ext a
      have := congrFun (congrFun hQ.2.2 a) 0
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact this

end SchattenPDeepLinearCriticalExponents
