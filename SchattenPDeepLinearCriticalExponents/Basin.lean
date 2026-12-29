/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.MaxStable

/-!
# Straight lines on the basin

Theorem B2 of the written proof (Section 6), for `L ≥ 2`, `p = 2 L`, a target of rank `r ≥ 1` and
widths at least `r`: the set `B_p` is open and nonempty, it contains every start whose alignment
exceeds `(‖M‖_F² - s_r²) ^ (1/2)`, and from every start in it the product and the loss follow the
straight line.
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

theorem two_L_facts (hL : 2 ≤ L) {p : ℝ≥0} (hp : p = 2 * L) : 1 < p ∧ (L : ℝ≥0) < p ∧ (p : ℝ) = 2 * L := by
  have h1 : (1 : ℝ≥0) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine ⟨?_, ?_, by rw [hp]; push_cast; ring⟩
  · rw [hp]; exact_mod_cast (by omega : 1 < 2 * L)
  · rw [hp]; exact_mod_cast (by omega : L < 2 * L)

theorem alignMax_two (hL : 2 ≤ L) {p : ℝ≥0} (hp : p = 2 * L) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    alignMax L p M = schatten 2 M := by
  obtain ⟨h1, h2, h3⟩ := two_L_facts hL hp
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  rw [← dnorm_div_nat (by omega) h2, two_L_div (by omega) hp, dnorm, ite_eq_right (by norm_num), schatten,
    ite_eq_right (by norm_num)]
  norm_num

theorem jmax_two (hL : 2 ≤ L) {p : ℝ≥0} (hp : p = 2 * L) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    jmax L p M = schatten 2 M := by
  rw [jmax, ite_eq_left (two_L_facts hL hp).2.1, alignMax_two hL hp]

theorem IsCompactSVD.sq_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) : schatten 2 M ^ 2 = ∑ i, s i ^ 2 := by
  rw [← frob_self_eq_sq, show M = dec U s V from hM.2.2.2.2, frob_dec_same hM.1 hM.2.1]
  simp only [sq]

theorem IsCompactSVD.ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) (hr : 0 < r) : M ≠ 0 := by
  intro h0
  have := hM.sval_eq 0
  rw [h0, sval_zero_matrix, dite_eq_left hr] at this
  exact (hM.2.2.2.1 ⟨0, hr⟩).ne this

/-- The explicit part of the set `B_p` in Theorem B2. -/
theorem gap_two (hL : 2 ≤ L) {p : ℝ≥0} (hp : p = 2 * L) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) :
    √(schatten 2 M ^ 2 - s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ^ 2) < jmax L p M ∧
    ∀ W ∈ criticalSet (h := h) p M, √(schatten 2 M ^ 2 - s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ^ 2) < align p M W →
      align p M W = jmax L p M := by
  obtain ⟨hp1, hpL, hpr⟩ := two_L_facts hL hp
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hm := hM.sq_eq
  have hm0 : 0 ≤ schatten 2 M := schatten_nonneg _ _
  have hs := hM.2.2.2.1
  have e1 : (p : ℝ) / (p - L) = (2 : ℕ) := by
    have : (p : ℝ) - L = L := by rw [hpr]; ring
    rw [this, hpr]; push_cast; field_simp
  have e2 : ((p : ℝ) - L) / p = 1 / 2 := by
    have : (p : ℝ) - L = L := by rw [hpr]; ring
    rw [this, hpr]; field_simp
  rw [jmax_two hL hp]
  constructor
  · rw [Real.sqrt_lt' (schatten_pos (by norm_num) (hM.ne_zero hr))]
    have := pow_pos (hs ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) 2
    linarith
  · intro W hW hlt
    have h1 := critical_set_description hL hr M U s V hM hw p hp1 hpL.ne'
    obtain ⟨k, e, Q, hk, hkr, hQ, rfl⟩ := (h1.1 W).1 hW
    have h2 := h1.2 k e Q hk hQ
    rw [h2, e1, e2] at hlt ⊢
    simp only [Real.rpow_natCast] at hlt ⊢
    rw [← Real.sqrt_eq_rpow] at hlt ⊢
    have h3 := (Real.sqrt_lt_sqrt_iff_of_pos (Finset.sum_pos (fun i _ => pow_pos (hs (e i)) 2)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)).1 hlt
    have hall : ∀ j, j ∈ Finset.univ.map e := by
      intro j
      by_contra hj
      have h4 : ∑ i, s (e i) ^ 2 = ∑ x ∈ Finset.univ.map e, s x ^ 2 := by rw [Finset.sum_map]
      have h5 : ∑ x ∈ Finset.univ.map e, s x ^ 2 + s j ^ 2 ≤ ∑ x, s x ^ 2 := by
        rw [add_comm, ← Finset.sum_insert (f := fun x => s x ^ 2) hj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      have h6 : s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ^ 2 ≤ s j ^ 2 :=
        pow_le_pow_left₀ (hs _).le (hM.2.2.1 (Fin.mk_le_mk.2 (by omega))) 2
      rw [h4, hm] at h3
      linarith
    have h7 : ∑ i, s (e i) ^ 2 = ∑ x, s x ^ 2 := by
      rw [← Finset.eq_univ_iff_forall.2 hall, Finset.sum_map]
    rw [h7, ← hm, Real.sqrt_sq hm0]

/-- The first half of the uniformity (6.1) of the written proof, for the early flow. -/
theorem basin_time {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {Wbar : Layers h} (hW : Wbar ∈ basin p M) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < alignMax L p M) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ Y, GFlow p M 0 Y → Y 0 = Wbar → 0 < frob M (net (Y T)) ∧ θ < align p M (Y T) := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  by_contra! hcon
  choose Y h1 h2 h3 using fun n : ℕ => hcon n (Nat.cast_nonneg n)
  obtain ⟨φ, Z, hφ, hZ, hZ0, hlim⟩ := exists_limit_gflow hp1 M (c := fun _ => 0) tendsto_const_nhds h1 (w := Wbar)
    (by simp only [h2]; exact tendsto_const_nhds)
  have h4 : ∀ T : ℝ, 0 ≤ T → 0 < frob M (net (Z T)) → align p M (Z T) ≤ θ := by
    intro T hT hf
    by_contra! hgt
    have h5 : Tendsto (fun n => Y (φ n) T) atTop (𝓝 (Z T)) := (hlim T).tendsto_at ⟨hT, le_rfl⟩
    have h6 := (((continuous_f M).tendsto (Z T)).comp h5).eventually (lt_mem_nhds hf)
    have h7 := ((continuousAt_align hp0 hf.ne').tendsto.comp h5).eventually (lt_mem_nhds hgt)
    have h8 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop
    obtain ⟨n, ⟨h9, h10⟩, h11⟩ := ((h6.and h7).and (h8.eventually_ge_atTop T)).exists
    exact absurd (h3 (φ n) ((h1 _).frob_pos hp1 hT h11 h9)) (not_le.2 (lt_of_lt_of_le h10
      ((h1 _).align_le hp1 hT h11 h9)))
  have h5 := hW Z (earlyFlow_iff_gflow.2 hZ) hZ0
  obtain ⟨T, hT, hT0⟩ := ((h5.eventually (lt_mem_nhds hθ)).and (eventually_ge_atTop 0)).exists
  have hf : 0 < frob M (net (Z T)) := by
    by_contra h6
    exact absurd (hθ0.trans_lt hT) (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h6)
      (Finset.prod_nonneg fun _ _ => schatten_nonneg _ _)))
  exact absurd (h4 T hT0 hf) (not_le.2 hT)

/-- The uniformity (6.1) of the written proof, for the early flow and for the rescaled flow at once. -/
theorem basin_uniform {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {Wbar : Layers h} (hW : Wbar ∈ basin p M) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < alignMax L p M) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ ρ > (0 : ℝ), ∀ c ∈ Ico 0 ρ, ∀ Y, GFlow p M c Y → dist (Y 0) Wbar < ρ →
      0 < frob M (net (Y T)) ∧ θ < align p M (Y T) := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨T, hT, hall⟩ := basin_time hp hW hθ0 hθ
  refine ⟨T, hT, ?_⟩
  by_contra! hcon
  choose c hc Y h1 h2 h3 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc0 : Tendsto c atTop (𝓝 0) := squeeze_zero (fun n => (hc n).1) (fun n => (hc n).2.le) hlim0
  have hY0 : Tendsto (fun n => Y n 0) atTop (𝓝 Wbar) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => (h2 n).le) hlim0)
  obtain ⟨φ, Z, hφ, hZ, hZ0, hlim⟩ := exists_limit_gflow hp1 M hc0 h1 hY0
  obtain ⟨hf, hgt⟩ := hall Z hZ hZ0
  have h5 : Tendsto (fun n => Y (φ n) T) atTop (𝓝 (Z T)) := (hlim T).tendsto_at ⟨hT, le_rfl⟩
  have h6 := (((continuous_f M).tendsto (Z T)).comp h5).eventually (lt_mem_nhds hf)
  have h7 := ((continuousAt_align hp0 hf.ne').tendsto.comp h5).eventually (lt_mem_nhds hgt)
  obtain ⟨n, h9, h10⟩ := (h6.and h7).exists
  exact absurd (h3 (φ n) h9) (not_le.2 h10)

/-- Theorem B1 also after the time at which the growth bound reaches `‖M‖_F`; this is (2.1) of the
written proof. -/
theorem certificate_all (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) {p : ℝ≥0}
    (hp : p = 2 * L) {W : ℝ → Layers h} (hW : Flow p M W) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hne : ∀ l, W t₀ l ≠ 0)
    (hle : growthBound p W t₀ t₀ ≤ schatten 2 M) {t : ℝ} (ht : t₀ ≤ t) :
    schatten 2 (net (W t) - min 1 (growthBound p W t₀ t / schatten 2 M) • M) ≤
      √(2 * (1 - align p M (W t₀) / schatten 2 M)) * schatten 2 M := by
  obtain ⟨hp1, hpL, hpr⟩ := two_L_facts hL hp
  have hp1' := coe_gt hp1
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1').ne'
  set m := schatten 2 M with hmdef
  have hm : 0 < m := schatten_pos (by norm_num) hM
  have hcert := (certificate hL M hM p hp W hW t₀ ht₀ hne).2
  have hJ : 0 ≤ 2 * (1 - align p M (W t₀) / m) := by
    have h1 := align_le_jmax (by omega) hp1 M (W t₀)
    rw [jmax_two hL hp] at h1
    have := (div_le_one hm).2 h1
    linarith
  have key : ∀ t, t₀ ≤ t → growthBound p W t₀ t ≤ m →
      schatten 2 (net (W t) - (growthBound p W t₀ t / m) • M) ≤ √(2 * (1 - align p M (W t₀) / m)) * m := by
    intro t ht hρ
    have h1 := hcert t ht hρ
    have hρ0 := growthBound_pos hp0 hne ht
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hJ]
    refine h1.trans ?_
    have : growthBound p W t₀ t ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hρ0.le hρ 2
    calc _ = 2 * (1 - align p M (W t₀) / m) * growthBound p W t₀ t ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hJ
  by_cases hρ : growthBound p W t₀ t ≤ m
  · rw [min_eq_right ((div_le_one hm).2 hρ)]
    exact key t ht hρ
  · push Not at hρ
    rw [min_eq_left ((one_le_div hm).2 hρ.le), one_smul]
    obtain ⟨t₁, ht₁, hρ₁⟩ := intermediate_value_Icc ht (contDiff_growthBound p W t₀).continuous.continuousOn
      (show m ∈ Icc _ _ from ⟨hle, hρ.le⟩)
    have h1 := key t₁ ht₁.1 hρ₁.le
    rw [hρ₁, div_self hm.ne', one_smul] at h1
    refine le_trans ?_ h1
    have h2 := (flow_iff_gflow.1 hW).mono_pot hp1' (ht₀.trans ht₁.1) ht₁.2
    have h3 : ∀ t, schatten 2 (net (W t) - M) ^ 2 = frob M M - 2 * pot M 1 (W t) := fun t => by
      rw [← frob_self_eq_sq, frob_sub_self, pot, frob_comm (net (W t)) M]; ring
    refine le_of_sq_le_sq ?_ (schatten_nonneg _ _)
    rw [h3, h3]; linarith

theorem min_div_mul {m x : ℝ} (hm : 0 < m) : min 1 (x / m) * m = min m x := by
  rw [min_mul_of_nonneg _ _ hm.le, one_mul, div_mul_cancel₀ _ hm.ne']

/-- Changes the growth bound into the power of the time in Section 6. -/
theorem clip_pow (hL : 0 < L) {m : ℝ} (hm : 0 < m) :
    ∃ C > (0 : ℝ), ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |min m (x ^ L) - min m (y ^ L)| ≤ C * |x - y| := by
  set R := m ^ (1 / (L : ℝ)) with hR
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hR0 : 0 < R := Real.rpow_pos_of_pos hm _
  have hRL : R ^ L = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, one_div_mul_cancel hLr.ne', Real.rpow_one]
  have h1 : ∀ x : ℝ, 0 ≤ x → min m (x ^ L) = (min R x) ^ L := fun x hx => by
    rcases le_total R x with h | h
    · rw [min_eq_left h, hRL, min_eq_left]; rw [← hRL]; exact pow_le_pow_left₀ hR0.le h L
    · rw [min_eq_right h, min_eq_right]; rw [← hRL]; exact pow_le_pow_left₀ hx h L
  refine ⟨L * R ^ (L - 1), by positivity, fun x y hx hy => ?_⟩
  rw [h1 x hx, h1 y hy]
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  have h2 : max |min R x| |min R y| ≤ R := by
    rw [abs_of_nonneg (le_min hR0.le hx), abs_of_nonneg (le_min hR0.le hy)]
    exact max_le (min_le_left _ _) (min_le_left _ _)
  have h3 : |min R x - min R y| ≤ |x - y| := by
    have := abs_min_sub_min_le_max R x R y
    simpa using this
  calc |min R x - min R y| * L * max |min R x| |min R y| ^ (L - 1) ≤ |x - y| * L * R ^ (L - 1) := by
        have h4 : 0 ≤ max |min R x| |min R y| := le_max_of_le_left (abs_nonneg _)
        gcongr
    _ = _ := by ring

theorem schatten_two_sub_smul {m n : ℕ} (A M : Matrix (Fin m) (Fin n) ℝ) (a b : ℝ) :
    schatten 2 (A - a • M) ≤ schatten 2 (A - b • M) + |b - a| * schatten 2 M := by
  have h1 : A - a • M = (A - b • M) + (b - a) • M := by rw [sub_smul]; abel
  have h2 : schatten 2 ((b - a) • M) = |b - a| * schatten 2 M := by
    rcases le_total 0 (b - a) with h | h
    · rw [schatten_smul (by norm_num) h, abs_of_nonneg h]
    · have : (b - a) • M = -((-(b - a)) • M) := by rw [neg_smul, neg_neg]
      rw [this, schatten_neg, schatten_smul (by norm_num) (by linarith), abs_of_nonpos h]
  rw [h1, ← h2]
  exact schatten_add_le (by norm_num) _ _

/-- Compares the growth bound with powers of the time in Section 6. -/
theorem growthBound_bounds {p : ℝ≥0∞} (hp : 1 < p) {W : ℝ → Layers h} (hS : Speed p W) {t₀ t b : ℝ} (ht₀ : 0 ≤ t₀)
    (ht : t₀ ≤ t) (hb : ∀ l, schatten p (lay (W 0) l) ≤ b) :
    (t - t₀) ^ L ≤ growthBound p W t₀ t ∧ growthBound p W t₀ t ≤ (t + b) ^ L := by
  constructor
  · calc (t - t₀) ^ L = ∏ _l : Fin L, (t - t₀) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.2 ht) fun l _ =>
          le_add_of_nonneg_right (schatten_nonneg _ _)
  · calc growthBound p W t₀ t ≤ ∏ _l : Fin L, (t + b) := by
          refine Finset.prod_le_prod₀ (fun l _ => add_nonneg (sub_nonneg.2 ht) (schatten_nonneg _ _)) fun l _ => ?_
          have h1 := hS.schatten_le hp le_rfl ht₀ l
          have h2 := hb l
          change t - t₀ + schatten p (lay (W t₀) l) ≤ _
          linarith
      _ = _ := by simp

theorem net_le_early (hL : 2 ≤ L) {p : ℝ≥0} (hp : p = 2 * L) {W : ℝ → Layers h} (hS : Speed p W) {t b : ℝ}
    (ht : 0 ≤ t) (hb : ∀ l, schatten p (lay (W 0) l) ≤ b) : schatten 2 (net (W t)) ≤ (t + b) ^ L := by
  have hp1 := coe_gt (two_L_facts hL hp).1
  have h1 := schatten_net_le (by omega : 0 < L) (zero_lt_one.trans hp1).ne' (W t)
  rw [two_L_div (by omega) hp] at h1
  refine h1.trans ?_
  calc _ ≤ ∏ _l : Fin L, (t + b) := Finset.prod_le_prod₀ (fun _ _ => schatten_nonneg _ _) fun l _ => by
        have h1 := hS.schatten_le hp1 le_rfl ht l
        linarith [hb l]
    _ = _ := by simp

theorem followsLine_of_mem_basin (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0)
    {p : ℝ≥0} (hp : p = 2 * L) {Wbar : Layers h} (hW : Wbar ∈ basin p M) : FollowsLine p M Wbar := by
  obtain ⟨hp1, hpL, hpr⟩ := two_L_facts hL hp
  have hL0 : 0 < L := by omega
  have hp1' := coe_gt hp1
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1').ne'
  set m := schatten 2 M with hmdef
  have hm : 0 < m := schatten_pos (by norm_num) hM
  have hamax : alignMax L p M = m := alignMax_two hL hp M
  intro η hη
  -- the size of the defect of the alignment
  set e : ℝ := min 1 ((η / (2 * m)) ^ 2 / 2) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have he1 : √(2 * e) * m ≤ η / 2 := by
    have h1 : √(2 * e) ≤ η / (2 * m) := by
      rw [Real.sqrt_le_left (by positivity)]
      have := min_le_right 1 ((η / (2 * m)) ^ 2 / 2)
      linarith
    calc √(2 * e) * m ≤ η / (2 * m) * m := mul_le_mul_of_nonneg_right h1 hm.le
      _ = η / 2 := by field_simp
  obtain ⟨T, hT, ρ, hρ, huni⟩ := basin_uniform hp1 hW (θ := (1 - e) * m)
    (mul_nonneg (by linarith [min_le_left 1 ((η / (2 * m)) ^ 2 / 2)]) hm.le) (by rw [hamax]; nlinarith)
  set B := ∑ l, schatten p (lay Wbar l) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => schatten_nonneg _ _
  have hBl : ∀ l, schatten p (lay Wbar l) ≤ B := fun l =>
    Finset.single_le_sum (f := fun l => schatten p (lay Wbar l)) (fun _ _ => schatten_nonneg _ _) (Finset.mem_univ l)
  obtain ⟨C, hC, hclip⟩ := clip_pow hL0 hm
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ L < ρ ∧ C * (ε * (T + B)) ≤ η / 2 ∧ (ε * (T + B)) ^ L ≤ min m (η / 2) := by
    have h1 : Tendsto (fun ε : ℝ => ε ^ L) (𝓝 0) (𝓝 0) := by simpa [hL0.ne'] using (continuous_pow L).tendsto (0 : ℝ)
    have h2 : Tendsto (fun ε : ℝ => ε * (T + B)) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun ε : ℝ => ε * (T + B) := by fun_prop
      simpa using h2.tendsto 0
    have h3 := h2.const_mul C
    have h4 := h1.comp h2
    rw [mul_zero] at h3
    exact (((h1.eventually (gt_mem_nhds hρ)).and ((h3.eventually (ge_mem_nhds (half_pos hη))).and
      (h4.eventually (ge_mem_nhds (lt_min hm (half_pos hη)))))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  refine ⟨ε₀, hε₀, fun ε hε W hWf hW0 t ht => ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ := hsub hε
  have hε0 : 0 < ε := hε.1
  have hG := flow_iff_gflow.1 hWf
  have hS := hG.speed hp1'
  have hb : ∀ l, schatten p (lay (W 0) l) ≤ ε * B := fun l => by
    rw [hW0]
    have : schatten p (lay (ε • Wbar) l) = ε * schatten p (lay Wbar l) := schatten_smul hp0 hε0.le (lay Wbar l)
    rw [this]
    exact mul_le_mul_of_nonneg_left (hBl l) hε0.le
  have hTB : ε * (T + B) = ε * T + ε * B := mul_add _ _ _
  have hεT : 0 ≤ ε * T := by positivity
  have hεB : 0 ≤ ε * B := by positivity
  rw [lineDist]
  change schatten 2 (net (W t) - min 1 (t ^ L / m) • M) ≤ η
  rcases le_total t (ε * T) with hcase | hcase
  · have h1 := net_le_early hL hp hS ht hb
    have h2 : (t + ε * B) ^ L ≤ (ε * (T + B)) ^ L := pow_le_pow_left₀ (by positivity) (by linarith) L
    have h3 : t ^ L ≤ (ε * (T + B)) ^ L := pow_le_pow_left₀ ht (by linarith) L
    have h4 := schatten_two_sub_smul (net (W t)) M (min 1 (t ^ L / m)) 0
    rw [zero_smul, sub_zero, zero_sub, abs_neg, abs_of_nonneg (le_min zero_le_one (by positivity)),
      min_div_mul hm] at h4
    have h5 := min_le_right m (t ^ L)
    have h6 := min_le_right m (η / 2)
    linarith
  · have hY := hG.rescale hL0 hp1' hε0
    have h1 := huni (1 * ε ^ L) ⟨by positivity, by rwa [one_mul]⟩ _ hY (by
      simp only [mul_zero, hW0, smul_smul, inv_mul_cancel₀ hε0.ne', one_smul, dist_self]; exact hρ)
    simp only [net_smul, frob_smul_right, align_smul hL0 hp0 M (inv_pos.2 hε0)] at h1
    have h2 : frob M (net (W (ε * T))) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1; exact lt_irrefl _ h1.1
    have hne : ∀ l, W (ε * T) l ≠ 0 := fun l h0 => (grad_ne_zero_lay h2 l).2 h0
    have hgb := growthBound_bounds hp1' hS hεT le_rfl hb
    have hle : growthBound p W (ε * T) (ε * T) ≤ m := by
      refine hgb.2.trans ?_
      rw [← hTB]
      exact hs3.trans (min_le_left _ _)
    have h3 := certificate_all hL hM hp hWf hεT hne hle hcase
    have h4 : √(2 * (1 - align p M (W (ε * T)) / m)) * m ≤ η / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hm.le) he1
      have : 1 - e ≤ align p M (W (ε * T)) / m := by rw [le_div_iff₀ hm]; exact h1.2.le
      linarith
    have h5 := schatten_two_sub_smul (net (W t)) M (min 1 (t ^ L / m)) (min 1 (growthBound p W (ε * T) t / m))
    have h6 : |min 1 (growthBound p W (ε * T) t / m) - min 1 (t ^ L / m)| * m =
        |min m (growthBound p W (ε * T) t) - min m (t ^ L)| := by
      rw [← min_div_mul hm, ← min_div_mul hm, ← sub_mul, abs_mul, abs_of_pos hm]
    have h7 : |min m (growthBound p W (ε * T) t) - min m (t ^ L)| ≤ C * (ε * (T + B)) := by
      obtain ⟨g1, g2⟩ := growthBound_bounds hp1' hS hεT hcase hb
      rw [abs_le]
      constructor
      · have h8 := (abs_le.1 (hclip (t - ε * T) t (sub_nonneg.2 hcase) ht)).1
        have h9 : |t - ε * T - t| = ε * T := by rw [show t - ε * T - t = -(ε * T) by ring, abs_neg, abs_of_nonneg hεT]
        rw [h9] at h8
        have h10 := min_le_min_left m g1
        have h11 : C * (ε * T) ≤ C * (ε * (T + B)) := mul_le_mul_of_nonneg_left (by linarith) hC.le
        linarith
      · have h8 := (abs_le.1 (hclip (t + ε * B) t (by positivity) ht)).2
        rw [add_sub_cancel_left, abs_of_nonneg hεB] at h8
        have h10 := min_le_min_left m g2
        have h11 : C * (ε * B) ≤ C * (ε * (T + B)) := mul_le_mul_of_nonneg_left (by linarith) hC.le
        linarith
    change _ ≤ _ + _ * m at h5
    rw [h6] at h5
    linarith

/-- The statement on the loss in Theorem B2. -/
theorem FollowsLine.loss {p : ℝ≥0∞} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) {Wbar : Layers h}
    (hW : FollowsLine p M Wbar) : LossFollowsLine p M Wbar := by
  set m := schatten 2 M with hmdef
  have hm : 0 < m := schatten_pos (by norm_num) hM
  intro η hη
  set η₁ := min 1 (2 * η / (2 * m + 1)) with hη₁
  have hη₁0 : 0 < η₁ := lt_min one_pos (by positivity)
  obtain ⟨ε₀, hε₀, hall⟩ := hW η₁ hη₁0
  refine ⟨ε₀, hε₀, fun ε hε W hWf hW0 t ht => ?_⟩
  have h1 := hall ε hε W hWf hW0 t ht
  rw [lineDist] at h1
  change schatten 2 (net (W t) - min 1 (t ^ L / m) • M) ≤ η₁ at h1
  set μ := min 1 (t ^ L / m)
  have hb : max 0 (m - t ^ L) = (1 - μ) * m := by
    rw [sub_mul, min_div_mul hm, one_mul]
    rcases le_total m (t ^ L) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), sub_self]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  have hμ : 0 ≤ 1 - μ := sub_nonneg.2 (min_le_left _ _)
  have hμ0 : 0 ≤ μ := le_min zero_le_one (by positivity)
  have h2 : schatten 2 (M - net (W t)) ≤ (1 - μ) * m + η₁ := by
    have e : M - net (W t) = (1 - μ) • M - (net (W t) - μ • M) := by rw [sub_smul, one_smul]; abel
    rw [e]
    refine (schatten_sub_le (by norm_num) _ _).trans ?_
    rw [schatten_smul (by norm_num) hμ]
    exact add_le_add le_rfl h1
  have h3 : (1 - μ) * m ≤ schatten 2 (M - net (W t)) + η₁ := by
    have e : (1 - μ) • M = (M - net (W t)) + (net (W t) - μ • M) := by rw [sub_smul, one_smul]; abel
    have := schatten_add_le (p := 2) (by norm_num) (M - net (W t)) (net (W t) - μ • M)
    rw [← e, schatten_smul (by norm_num) hμ] at this
    linarith
  rw [SchattenPDeepLinearCriticalExponents.loss]
  change |schatten 2 (M - net (W t)) ^ 2 / 2 - max 0 (m - t ^ L) ^ 2 / 2| ≤ η
  rw [hb]
  set a := schatten 2 (M - net (W t))
  have ha : 0 ≤ a := schatten_nonneg _ _
  set b := (1 - μ) * m
  have hb0 : 0 ≤ b := mul_nonneg hμ hm.le
  have hbm : b ≤ m := by
    calc b ≤ 1 * m := mul_le_mul_of_nonneg_right (by linarith) hm.le
      _ = m := one_mul _
  have h4 : |a - b| ≤ η₁ := abs_le.2 ⟨by linarith, by linarith⟩
  have h5 : η₁ * (2 * m + 1) ≤ 2 * η := by
    have := min_le_right 1 (2 * η / (2 * m + 1))
    calc η₁ * (2 * m + 1) ≤ 2 * η / (2 * m + 1) * (2 * m + 1) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  have h6 : a ^ 2 / 2 - b ^ 2 / 2 = (a - b) * (a + b) / 2 := by ring
  rw [h6, abs_div, abs_mul, abs_of_nonneg (add_nonneg ha hb0), abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h7 : a + b ≤ 2 * m + 1 := by linarith [min_le_left 1 (2 * η / (2 * m + 1))]
  have h8 : |a - b| * (a + b) ≤ η₁ * (2 * m + 1) := mul_le_mul h4 h7 (by positivity) hη₁0.le
  linarith

/-- The openness in Theorem B2, from the gap `exists_gap` and the uniformity `basin_uniform`. -/
theorem isOpen_basin (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : L < p) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) : IsOpen (basin (h := h) p M) := by
  have hL0 : 0 < L := by omega
  obtain ⟨g, hg0, hg1, hg2⟩ := exists_gap (h := h) hL hp hr hM hw
  have hjm : jmax L p M = alignMax L p M := by rw [jmax, ite_eq_left hpL]
  rw [Metric.isOpen_iff]
  intro Wbar hW
  obtain ⟨T, hT, ρ, hρ, huni⟩ := basin_uniform hp hW hg0 (hjm ▸ hg1)
  refine ⟨ρ, hρ, fun W' hW' Y hY hY0 => ?_⟩
  have hG := earlyFlow_iff_gflow.1 hY
  obtain ⟨h1, h2⟩ := huni 0 ⟨le_rfl, hρ⟩ Y hG (by rw [hY0]; exact hW')
  rw [← hjm]
  exact (hG.tendsto_jmax hL0 hp hg0 hg2 hT h1 h2).1

end

/-- **Theorem B2, straight lines on the basin.** Let `L ≥ 2` and `p = 2 L`, and let all widths be at
least `r = rank M ≥ 1`. The set `B_{2L}` is open and nonempty. It contains every `W̄` with `J_{2L}(W̄) >
(‖M‖_F² - s_r²) ^ (1/2)`, where `s_r` is the smallest nonzero singular value. From every `W̄` in
`B_{2L}`, and along every choice of solutions, the product follows the straight line to `M`, and the loss
follows `(1/2) max(0, ‖M‖_F - t ^ L)²`, uniformly on `[0, ∞)`. -/
theorem straight_line_on_basin {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : p = 2 * L) :
    IsOpen (basin p M) ∧ (basin p M).Nonempty ∧
    (∀ Wbar : Layers h, √(schatten 2 M ^ 2 - s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ^ 2) < align p M Wbar →
      Wbar ∈ basin p M) ∧
    ∀ Wbar ∈ basin p M, FollowsLine p M Wbar ∧ LossFollowsLine p M Wbar := by
  obtain ⟨hp1, hpL, hpr⟩ := two_L_facts hL hp
  have hL0 : 0 < L := by omega
  have hM0 := hM.ne_zero hr
  have hjm : jmax L p M = alignMax L p M := by rw [jmax, ite_eq_left hpL]
  obtain ⟨hg1, hg2⟩ := gap_two (h := h) hL hp hr hM hw
  have hmem : ∀ Wbar : Layers h, √(schatten 2 M ^ 2 - s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ^ 2) < align p M Wbar →
      Wbar ∈ basin p M := by
    intro Wbar hlt Y hY hY0
    have hG := earlyFlow_iff_gflow.1 hY
    rw [← hY0] at hlt
    have hf : 0 < frob M (net (Y 0)) := by
      by_contra h6
      exact absurd ((Real.sqrt_nonneg _).trans_lt hlt) (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h6)
        (Finset.prod_nonneg fun _ _ => schatten_nonneg _ _)))
    rw [← hjm]
    exact (hG.tendsto_jmax hL0 hp1 (Real.sqrt_nonneg _) hg2 le_rfl hf hlt).1
  refine ⟨isOpen_basin hL hp1 hpL hr hM hw, ?_, hmem, fun Wbar hW => ?_⟩
  · obtain ⟨W₀, h1, h2⟩ := exists_critical_jmax (h := h) hL hp1 hr hM hw
    exact ⟨W₀, hmem W₀ (by rw [h2]; exact hg1)⟩
  · have := followsLine_of_mem_basin hL hM0 hp hW
    exact ⟨this, this.loss hM0⟩

end SchattenPDeepLinearCriticalExponents
