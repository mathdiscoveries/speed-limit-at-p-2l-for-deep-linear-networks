/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.TheoremA
public import SchattenPDeepLinearCriticalExponents.TraceFlow

/-!
# The trace norm attains the speed limit

For `p = 1`, `L ≥ 2`, `M ≠ 0` and widths at least the rank of `M`, there is one start `W̄` with layers of
trace norm at most one such that for every small `ε > 0` some solution from `ε W̄` has the product `M` at
the time `T_1^* - ε`. For finite `p > 1`, the entries of an aligned balanced solution from a small positive
start grow with total speed at least one, at almost every time until the product is `M`. So for the start
`ε W̄` the product is `M` at the time `T_1^* - ε` for each of these `p`, and the solution for `p = 1` is the
limit of a subsequence of such solutions for exponents that decrease to `1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

/-- The entries of the steepest direction at an aligned state have total speed at least one, which gives
the bound in `aligned_hits`. -/
theorem one_le_sum_dir {p : ℝ} (hp : 1 < p) {g : Fin r → ℝ} (hg : ∀ i, 0 ≤ g i) (hne : g ≠ 0) :
    1 ≤ ∑ i, (nrm p g)⁻¹ * ph p (g i) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hN := nrm_pos (p := p) hne
  set x : Fin r → ℝ := fun i => (nrm p g)⁻¹ * ph p (g i) with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => by
    simp only [hx, ph_of_nonneg (hg i)]
    exact mul_nonneg (inv_nonneg.2 hN.le) (Real.rpow_nonneg (hg i) _)
  have hD : nrm p g ^ p = ∑ i, g i ^ (p / (p - 1)) := by
    rw [nrm, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hg i)]
  have hsum : ∑ i, x i ^ p = 1 := by
    have h1 : ∀ i, x i ^ p = (nrm p g ^ p)⁻¹ * g i ^ (p / (p - 1)) := fun i => by
      simp only [hx, ph_of_nonneg (hg i)]
      rw [Real.mul_rpow (inv_nonneg.2 hN.le) (Real.rpow_nonneg (hg i) _), Real.inv_rpow hN.le, ← Real.rpow_mul (hg i)]
      congr 2; field_simp
    simp only [h1]
    rw [← Finset.mul_sum, ← hD, inv_mul_cancel₀ (Real.rpow_pos_of_pos hN _).ne']
  rw [← hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : x i ^ p ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun i => x i ^ p) (fun i _ => Real.rpow_nonneg (hx0 i) _) (Finset.mem_univ i)
  have h2 : x i ≤ 1 := by
    by_contra! h3
    exact absurd h1 (not_le.2 (Real.one_lt_rpow h3 hp0))
  calc x i ^ p ≤ x i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' (hx0 i) h2 zero_le_one hp.le
    _ = x i := Real.rpow_one _

/-- The step of `trace_solution` for finite `p > 1`. It is about the modes in the frame `Q` only, which may
leave out some positive singular values of `M`. In `trace_solution` it has all of them, and there the
product is `M`. The bound for `T` does not depend on `p`, which the limit `p → 1` needs. -/
theorem aligned_hits (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s b : Fin r → ℝ} (hb : ∀ i, 0 < b i) (hbs : ∀ i, b i ^ L = s i)
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q)
    {u : ℝ → Fin r → ℝ} (hF : Flow p M fun t => diagLayers Q fun _ => u t)
    (h0 : ∀ i, 0 < u 0 i ∧ u 0 i ^ L < s i) {T : ℝ} (hT0 : 0 ≤ T) (hT : ∑ i, b i ≤ T + ∑ i, u 0 i) : u T = b := by
  have hL0 : 0 < L := by omega
  have hs : ∀ i, 0 < s i := fun i => hbs i ▸ pow_pos (hb i) L
  obtain ⟨hbd, hmono⟩ := aligned_bounds hL hp hs hQ hF h0
  have hub : ∀ t, 0 ≤ t → ∀ i, u t i ≤ b i := fun t ht i =>
    (pow_le_pow_iff_left₀ (hbd t ht i).1.le (hb i).le hL0.ne').1 ((hbd t ht i).2.trans (hbs i).ge)
  have hall : gam L s (u T) = 0 → u T = b := fun h1 => by
    ext i
    have h2 := congrFun h1 i
    rw [gam, Pi.zero_apply, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · refine (pow_left_inj₀ (hbd T hT0 i).1.le (hb i).le hL0.ne').1 ?_
      rw [hbs]; linarith
    · exact absurd h2 (pow_pos (hbd T hT0 i).1 _).ne'
  by_cases hγ : gam L s (u T) = 0
  · exact hall hγ
  have hne : ∀ t ∈ Ioo 0 T, gam L s (u t) ≠ 0 := by
    intro t ht h1
    apply hγ
    ext i
    have h2 := congrFun h1 i
    rw [gam, Pi.zero_apply, mul_eq_zero] at h2
    have h3 : u t i ^ L = s i := by
      rcases h2 with h2 | h2
      · linarith
      · exact absurd h2 (pow_pos (hbd t ht.1.le i).1 _).ne'
    have h4 := pow_le_pow_left₀ (hbd t ht.1.le i).1.le (hmono t T ht.1.le ht.2.le i) L
    have h5 : u T i ^ L = s i := le_antisymm (hbd T hT0 i).2 (h3 ▸ h4)
    rw [gam, h5, sub_self, zero_mul, Pi.zero_apply]
  have hAC : IsAC fun t => ∑ i, u t i := IsAC.sum _ fun i _ => aligned_isAC hL0 hQ.1 hF.1 i
  have h1 := hAC.sub_ge (c := 1) le_rfl hT0 (by
    filter_upwards [aligned_ode hL hp hQ hF] with t ht hmem
    obtain ⟨u', h2, -, -, h3⟩ := ht
    have h4 : HasDerivAt (fun t => ∑ i, u t i) (∑ i, u' i) t := HasDerivAt.fun_sum fun i _ => h2 i
    rw [h4.deriv, Finset.sum_congr rfl fun i _ => h3 (hne t hmem) i]
    exact one_le_sum_dir (by exact_mod_cast hp) (fun i => gam_nonneg (hbd t hmem.1.le i).1 (hbd t hmem.1.le i).2)
      (hne t hmem))
  have h2 : ∑ i, b i ≤ ∑ i, u T i := by linarith
  ext i
  exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hub T hT0 i).1
    (le_antisymm (Finset.sum_le_sum fun i _ => hub T hT0 i) h2)) i (Finset.mem_univ i)

/-- `T_1^* = ∑ s_i ^ (1/L)`. -/
theorem speedLimit_one (hL : 0 < L) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    speedLimit L 1 M = ∑ i : Fin (svdK M), sval M i ^ (1 / (L : ℝ)) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h0 : (1 : ℝ≥0∞) / (L : ℝ≥0∞) ≠ 0 := div_nat_ne_zero one_ne_zero L
  have h1 : (1 : ℝ≥0∞) / (L : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.one_ne_top (by exact_mod_cast hL.ne')
  have h2 : ((1 : ℝ≥0∞) / (L : ℝ≥0∞)).toReal = 1 / (L : ℝ) := by simp
  have h3 := schatten_rpow h0 h1 M
  rw [h2, sum_sval_svd M (f := fun x => x ^ (1 / (L : ℝ))) (Real.zero_rpow (by positivity))] at h3
  exact h3

/-- The attaining solution for `p = 1`. -/
theorem trace_solution (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0)
    (hw : ∀ k, svdK M ≤ h k) : ∃ Wbar : Layers h, UnitStart 1 Wbar ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀,
      ε < speedLimit L 1 M ∧
      ∃ W : ℝ → Layers h, Flow 1 M W ∧ W 0 = ε • Wbar ∧ net (W (speedLimit L 1 M - ε)) = M := by
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hr := svdK_pos_of_ne hM
  have hC := isCompactSVD_svd M
  have hTsum := speedLimit_one hL0 M
  have hT : 0 < speedLimit L 1 M := speedLimit_pos L (div_nat_ne_zero one_ne_zero L) hM
  set r := svdK M
  set T := speedLimit L 1 M
  set s : Fin r → ℝ := fun i => sval M i with hsd
  have hspos : ∀ i, 0 < s i := hC.2.2.2.1
  obtain ⟨Q, hQ, hQ0, hQL⟩ := exists_singular_frame hL0 hC (Function.Embedding.refl _) hw
  have hQ : IsSingularFrame M s Q := hQ
  have hMQ : M = dec (Q (Fin.last L)) s (Q 0) := by
    rw [hQ0, hQL]; exact hC.2.2.2.2
  set b : Fin r → ℝ := fun i => s i ^ (1 / (L : ℝ)) with hbd
  have hb : ∀ i, 0 < b i := fun i => Real.rpow_pos_of_pos (hspos i) _
  have hbs : ∀ i, b i ^ L = s i := fun i => by
    rw [hbd]; simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hspos i).le, one_div_mul_cancel hLr.ne', Real.rpow_one]
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set w : Fin r → ℝ := fun _ => 1 / r with hwd
  have hwsum : ∑ i, w i = 1 := by simp [hwd, hr0.ne']
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < T ∧ ∀ i, ε < b i := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < T := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε < b i := by
      rw [eventually_all]
      exact fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hb i))
    exact h1.and h2
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨diagLayers Q fun _ => w, fun l => ?_, ε₀, hε₀, fun ε hε => ⟨(hsub hε).1, ?_⟩⟩
  · change schatten 1 (lay (diagLayers Q fun _ => w) l) ≤ 1
    rw [lay_diagLayers, schatten_dec one_ne_zero ENNReal.one_ne_top (hQ.1 _) (hQ.1 _) fun i => by positivity]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    exact hwsum.le
  obtain ⟨hεT, hεb⟩ := hsub hε
  have hstart : ∀ i, 0 < (ε • w) i ∧ (ε • w) i ^ L < s i := fun i => by
    have h1 : 0 < (ε • w) i := by
      simp only [Pi.smul_apply, smul_eq_mul, hwd]; exact mul_pos hε.1 (by positivity)
    have h2 : (ε • w) i ≤ ε := by
      simp only [Pi.smul_apply, smul_eq_mul, hwd]
      exact mul_le_of_le_one_right hε.1.le ((div_le_one hr0).2 (by exact_mod_cast hr))
    exact ⟨h1, (hbs i) ▸ pow_lt_pow_left₀ (h2.trans_lt (hεb i)) h1.le hL0.ne'⟩
  choose u hu hu0 using fun n : ℕ => exists_aligned hL (one_lt_nearOne n) hQ (ε • w)
  obtain ⟨φ, Y, hφ, hY, hY0, hlim⟩ := exists_limit_flow_one M hu (w := diagLayers Q fun _ => ε • w)
    fun n => by simp only [hu0]
  refine ⟨Y, hY, ?_, ?_⟩
  · rw [hY0]
    exact (diagLin Q).map_smul ε fun _ => w
  · have h1 : ∀ n, u n (T - ε) = b := fun n => by
      refine aligned_hits hL (one_lt_nearOne n) hb hbs hQ (hu n) (by rw [hu0]; exact hstart) (by linarith) ?_
      rw [hu0]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, hwsum, mul_one, sub_add_cancel]
      exact hTsum.ge
    have h2 := hlim (T - ε) (by linarith)
    simp only [h1] at h2
    rw [← tendsto_nhds_unique tendsto_const_nhds h2, net_diag hL0 hQ.1]
    conv_rhs => rw [hMQ]
    congr 1
    ext i
    simp [hbs]

end SchattenPDeepLinearCriticalExponents
