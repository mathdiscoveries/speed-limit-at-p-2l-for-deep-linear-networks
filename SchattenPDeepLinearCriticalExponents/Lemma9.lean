/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.SdirLocal
public import SchattenPDeepLinearCriticalExponents.BlockGrad
public import SchattenPDeepLinearCriticalExponents.AlignedUnique
public import SchattenPDeepLinearCriticalExponents.Basin
public import SchattenPDeepLinearCriticalExponents.Gronwall

/-!
# Uniqueness before the first completion

Lemma 9 of the written proof, part of Theorem B4: for `L ≥ 2`, `p = 2 L` and an aligned balanced
start `ε w` with `w_i > 0` and `(ε w_i) ^ L < s_i` for all `i`, every solution of the flow coincides
with the aligned balanced solution until the first mode completes.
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

theorem contDiff_entry (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) : ContDiff ℝ 1 fun W : Layers h => W l i j := by
  fun_prop

theorem contDiff_pre (k : Fin (L + 1)) : ∀ i j, ContDiff ℝ 1 fun W : Layers h => pre W k i j := by
  induction k using Fin.induction with
  | zero => intro i j; simp only [pre_zero]; exact contDiff_const
  | succ l ih =>
    intro i j
    simp only [pre_succ, Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (contDiff_entry l i k).mul (ih k j)

theorem contDiff_suf (k : Fin (L + 1)) : ∀ i j, ContDiff ℝ 1 fun W : Layers h => suf W k i j := by
  induction k using Fin.reverseInduction with
  | last => intro i j; simp only [suf_last]; exact contDiff_const
  | cast l ih =>
    intro i j
    simp only [suf_castSucc, Matrix.mul_apply]
    exact ContDiff.sum fun k _ => (ih i k).mul (contDiff_entry l k j)

/-- A constant that compares the Frobenius norms of the layers with the norm of the weights. -/
def layF (h : Fin (L + 1) → ℕ) : ℝ := ∑ l : Fin L, √((h l.succ : ℝ) * h l.castSucc)

theorem layF_nonneg (h : Fin (L + 1) → ℕ) : 0 ≤ layF h := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem nF_lay_le (X : Layers h) (l : Fin L) : nF (lay X l) ≤ layF h * ‖X‖ := by
  have h1 : nF (lay X l) ≤ √((h l.succ : ℝ) * h l.castSucc) * ‖X‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), frob_eq_sum]
    calc ∑ i, ∑ j, lay X l i j * lay X l i j ≤ ∑ _i : Fin (h l.succ), ∑ _j : Fin (h l.castSucc), ‖X‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [← sq, ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          exact ((norm_le_pi_norm (X l i) j).trans (norm_le_pi_norm (X l) i)).trans (norm_le_pi_norm X l)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l : Fin L =>
    √((h l.succ : ℝ) * h l.castSucc)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ l)) (norm_nonneg _))

/-- The bound for differences of gradients in Lemma 9. -/
theorem grad_lipschitz (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (x₀ : Layers h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ρ > (0 : ℝ), ∀ W W' : Layers h, dist W x₀ < ρ → dist W' x₀ < ρ → ∀ l,
      nF (grad (res M 1 W) W l - grad (res M 1 W') W' l) ≤ K * ‖W - W'‖ := by
  have h1 : ContDiff ℝ 1 fun W : Layers h => (fun l i j => grad (res M 1 W) W l i j : Layers h) := by
    refine contDiff_pi.2 fun l => contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [grad, res, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, one_smul]
    exact ContDiff.sum fun k _ => (ContDiff.sum fun k' _ => (contDiff_suf _ _ _).mul
      (contDiff_const.sub (contDiff_pre _ _ _))).mul (contDiff_pre _ _ _)
  obtain ⟨K, t, ht, h2⟩ := (h1.contDiffAt (x := x₀)).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨layF h * K, mul_nonneg (layF_nonneg h) K.2, ρ, hρ, fun W W' hW hW' l => ?_⟩
  have h4 := h2.dist_le_mul W (h3 hW) W' (h3 hW')
  rw [dist_eq_norm, dist_eq_norm] at h4
  have h5 := nF_lay_le ((fun l i j => grad (res M 1 W) W l i j : Layers h) - (fun l i j => grad (res M 1 W') W' l i j)) l
  refine h5.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (layF_nonneg h)

/-- Gronwall's inequality for differences of two solutions. -/
theorem curve_zero {X : ℝ → Layers h} (hX : ∀ l i j, IsAC fun t => X t l i j) {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h0 : X a = 0) (hd : ∀ᵐ t : ℝ, t ∈ Ioo a b → ∃ X' : Layers h, (∀ l i j, HasDerivAt (fun s => X s l i j) (X' l i j) t) ∧
      ∀ l, nF (lay X' l) ≤ C * ‖X t‖) : ∀ t ∈ Icc a b, X t = 0 := by
  set f : ℝ → ℝ := fun t => ∑ l, ∑ i, ∑ j, X t l i j * X t l i j with hf
  have hfl : ∀ t, f t = ∑ l, frob (lay (X t) l) (lay (X t) l) := fun t => by
    simp only [hf, frob_eq_sum]; rfl
  have hle : ∀ t, ‖X t‖ ^ 2 ≤ f t := by
    intro t
    have hS : 0 ≤ f t := by rw [hfl]; exact Finset.sum_nonneg fun l _ => frob_self_nonneg _
    rw [← Real.sqrt_le_sqrt_iff hS, Real.sqrt_sq (norm_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      fun i => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine (abs_entry_le_nF (lay (X t) l) i j).trans (Real.sqrt_le_sqrt ?_)
    rw [hfl]
    exact Finset.single_le_sum (f := fun l => frob (lay (X t) l) (lay (X t) l)) (fun l _ => frob_self_nonneg _)
      (Finset.mem_univ l)
  have hAC : IsAC f := IsAC.sum _ fun l _ => IsAC.sum _ fun i _ => IsAC.sum _ fun j _ => (hX l i j).mul (hX l i j)
  have h1 := ac_gronwall (k := fun _ => 1 + L * C ^ 2) hab (hAC.on ha hab) (by simp) (by
    filter_upwards [hd] with t ht htab
    obtain ⟨X', d1, d2⟩ := ht htab
    refine ⟨_, HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (d1 l i j).mul (d1 l i j), ?_⟩
    have h2 : ∀ l, frob (lay X' l) (lay X' l) ≤ C ^ 2 * f t := fun l => by
      rw [← nF_sq]
      calc nF (lay X' l) ^ 2 ≤ (C * ‖X t‖) ^ 2 := pow_le_pow_left₀ (nF_nonneg _) (d2 l) 2
        _ = C ^ 2 * ‖X t‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hle t) (sq_nonneg C)
    calc ∑ l, ∑ i, ∑ j, (X' l i j * X t l i j + X t l i j * X' l i j)
        ≤ ∑ l, (frob (lay (X t) l) (lay (X t) l) + frob (lay X' l) (lay X' l)) := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [frob_eq_sum, frob_eq_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          change _ ≤ X t l i j * X t l i j + X' l i j * X' l i j
          nlinarith [mul_self_nonneg (X t l i j - X' l i j)]
      _ ≤ f t + ∑ _l : Fin L, C ^ 2 * f t := by
          rw [Finset.sum_add_distrib, ← hfl]
          exact add_le_add le_rfl (Finset.sum_le_sum fun l _ => h2 l)
      _ = (1 + L * C ^ 2) * f t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring) (by
    rw [hf]; simp [h0])
  intro t ht
  have h2 := (hle t).trans (h1 t ht)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))

theorem hasDerivAt_conj {m n : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (R' : Matrix (Fin n) (Fin n) ℝ)
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s => (R * A s * R') i j) ((R * A' * R') i j) t := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (HasDerivAt.fun_sum fun k' _ => (hA k' k).const_mul _).mul_const _

theorem isAC_conjL {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} {W : ℝ → Layers h} (hW : IsPath W) (l : Fin L)
    (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) : IsAC fun t => conjL Q (W t) l i j := by
  have : (fun t => conjL Q (W t) l i j) = fun t => ∑ k, (∑ k', refl (Q l.succ) i k' * W t l k' k) * refl (Q l.castSucc) k j := by
    funext t
    change (refl (Q l.succ) * lay (W t) l * refl (Q l.castSucc)) i j = _
    simp only [Matrix.mul_apply]; rfl
  rw [this]
  exact IsAC.sum _ fun k _ => (IsAC.sum _ fun k' _ => (IsAC.const _).mul (hW.entry l k' k)).mul (IsAC.const _)

theorem continuous_conjL (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) : Continuous (conjL Q) := by
  refine continuous_pi fun l => continuous_pi fun i => continuous_pi fun j => ?_
  have : (fun W : Layers h => conjL Q W l i j) =
      fun W => ∑ k, (∑ k', refl (Q l.succ) i k' * W l k' k) * refl (Q l.castSucc) k j := by
    funext W
    change (refl (Q l.succ) * lay W l * refl (Q l.castSucc)) i j = _
    simp only [Matrix.mul_apply]; rfl
  rw [this]
  fun_prop

theorem conjL_diagLayers {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : ∀ j, (Q j)ᵀ * Q j = 1)
    (v : Fin L → Fin r → ℝ) : conjL Q (diagLayers Q v) = diagLayers Q v := by
  funext l
  change refl (Q l.succ) * dec (Q l.succ) (v l) (Q l.castSucc) * refl (Q l.castSucc) = dec (Q l.succ) (v l) (Q l.castSucc)
  have h1 := conj_dec (refl (Q l.succ)) (refl (Q l.castSucc)) (Q l.succ) (v l) (Q l.castSucc)
  rw [refl_transpose, refl_mul_frame (hQ _), refl_mul_frame (hQ _)] at h1
  exact h1

theorem lay_diag_cop {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : ∀ j, (Q j)ᵀ * Q j = 1)
    (v : Fin L → Fin r → ℝ) (l : Fin L) : lay (diagLayers Q v) l * cop (Q l.castSucc) = 0 := by
  rw [lay_diagLayers, dec, Matrix.mul_assoc, frame_cop (hQ _), Matrix.mul_zero]

theorem target_blocks {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ}
    {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ} (hM : IsCompactSVD M U s V)
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsAlignedFrame U V Q) :
    refl (Q (Fin.last L)) * M * refl (Q 0) = M ∧ M * cop (Q 0) = 0 := by
  obtain ⟨h1, h2, h3⟩ := hQ
  have h4 : M = dec (Q (Fin.last L)) s (Q 0) := by rw [h2, h3]; exact hM.2.2.2.2
  constructor
  · have h5 := conj_dec (refl (Q (Fin.last L))) (refl (Q 0)) (Q (Fin.last L)) s (Q 0)
    rw [refl_transpose, refl_mul_frame (h1 _), refl_mul_frame (h1 _), ← h4] at h5
    exact h5
  · rw [h4, dec, Matrix.mul_assoc, frame_cop (h1 0), Matrix.mul_zero]

/-- Turns a solution into an ordinary differential equation where gradients do not vanish. -/
theorem flow_velocity {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : Layers h}
    {X : Layers h} {l : Fin L} (hX : IsSteepest p (res M 1 W) W l (X l)) (hG : grad (res M 1 W) W l ≠ 0) :
    lay X l = sdir p (grad (res M 1 W) W l) := by
  obtain ⟨h1, h2⟩ := (isSteepest_iff_dnorm (coe_gt hp) _ _ l _).1 hX
  exact eq_sdir (coe_gt hp) ENNReal.coe_ne_top hG h1 h2

/-- Lemma 9 near one time. The theorem follows by continuation. -/
theorem lemma9_local (hL : 2 ≤ L) (hr : 0 < r) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsAlignedFrame U V Q)
    {p : ℝ≥0} (hp : p = 2 * L) {W : ℝ → Layers h} (hW : Flow p M W) {u : ℝ → Fin r → ℝ}
    (hu : Flow p M fun t => diagLayers Q fun _ => u t) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu1 : ∀ i, 0 < u t₁ i ∧ u t₁ i ^ L < s i)
    (h1 : W t₁ = diagLayers Q fun _ => u t₁) : ∃ c > t₁, ∀ t ∈ Icc t₁ c, W t = diagLayers Q fun _ => u t := by
  obtain ⟨hp1, -, hpL⟩ := two_L_facts hL hp
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : 0 < L := by omega
  have hp2 : 2 ≤ p := by
    have : (2 : ℝ) ≤ p := by rw [hpL]; linarith
    exact_mod_cast this
  have hF := frame_of_aligned hM hQ
  obtain ⟨hMR, hMc⟩ := target_blocks hM hQ
  have hQ1 := hQ.1
  set e : ℝ := 1 / ((p : ℝ) - 1) with he
  set γ : Fin r → ℝ := gam L s (u t₁) with hγdef
  have hγ : ∀ i, 0 < γ i := fun i => mul_pos (sub_pos.2 (hu1 i).2) (pow_pos (hu1 i).1 _)
  have hGd : ∀ (v : Fin r → ℝ) l, grad (res M 1 (diagLayers Q fun _ => v)) (diagLayers Q fun _ => v) l =
      dec (Q l.succ) (gam L s v) (Q l.castSucc) := by
    intro v l
    rw [grad_res_diag hL hF]
    congr 1
    ext i
    rw [Finset.prod_const, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
      Fintype.card_fin, one_mul, gam]
  choose C hC δ hδ hloc using fun l : Fin L => sdir_local hr hp2 (hQ1 l.succ) (hQ1 l.castSucc) hγ
  set x₀ : Layers h := diagLayers Q fun _ => u t₁ with hx₀
  obtain ⟨K, hK, ρ, hρ, hlip⟩ := grad_lipschitz M x₀
  have : Nonempty (Fin L) := ⟨⟨0, hL0⟩⟩
  obtain ⟨lm, hlm⟩ := Finite.exists_min δ
  set ρ' := min ρ (δ lm / (K + 1)) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (div_pos (hδ lm) (by linarith))
  have hnear : ∀ Y : Layers h, dist Y x₀ < ρ' → ∀ l, nF (grad (res M 1 Y) Y l - dec (Q l.succ) γ (Q l.castSucc)) ≤ δ l := by
    intro Y hY l
    have h2 := hlip Y x₀ (hY.trans_le (min_le_left _ _)) (by rw [dist_self]; exact hρ) l
    rw [hGd] at h2
    refine h2.trans (le_trans ?_ (hlm l))
    have h3 : ‖Y - x₀‖ ≤ δ lm / (K + 1) := by rw [← dist_eq_norm]; exact (hY.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith [norm_nonneg (Y - x₀)]
  -- a common time interval
  have hWc : ContinuousOn W (Ici 0) := ((flow_iff_gflow.1 hW).speed (coe_gt hp1)).continuousOn
    (zero_lt_one.trans (coe_gt hp1)).ne'
  have huc : ContinuousOn (fun t => diagLayers Q fun _ => u t) (Ici 0) :=
    ((flow_iff_gflow.1 hu).speed (coe_gt hp1)).continuousOn (zero_lt_one.trans (coe_gt hp1)).ne'
  have hev : ∀ {Y : ℝ → Layers h}, ContinuousOn Y (Ici 0) → Y t₁ = x₀ → ∀ᶠ t in 𝓝[≥] t₁, dist (Y t) x₀ < ρ' := by
    intro Y hY hY1
    have h2 : Tendsto Y (𝓝[≥] t₁) (𝓝 x₀) := by
      rw [← hY1]
      exact (hY t₁ ht₁).mono (Ici_subset_Ici.2 ht₁)
    exact h2.eventually (Metric.ball_mem_nhds x₀ hρ'0)
  have hcx : conjL Q x₀ = x₀ := conjL_diagLayers hQ1 _
  obtain ⟨c, hc, hc'⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 ((hev hWc h1).and ((hev huc rfl).and
    (hev ((continuous_conjL Q).comp_continuousOn hWc) (by rw [Function.comp_apply, h1]; exact hcx))))
  have hc1 : t₁ < c := hc
  have hvW : ∀ᵐ t : ℝ, t ∈ Ioo t₁ c → ∃ X : Layers h, (∀ l i j, HasDerivAt (fun s => W s l i j) (X l i j) t) ∧
      ∀ l, lay X l = sdir p (grad (res M 1 (W t)) (W t) l) := by
    filter_upwards [ae_Ioo_of_ae hW.1.ae_hasDerivAt ht₁ (b := c), ae_Ioo_of_ae (flow_iff_gflow.1 hW).2 ht₁ (b := c)]
      with t d1 d2 ht
    refine ⟨velocity W t, d1 ht, fun l => flow_velocity hp1 (d2 ht l) ?_⟩
    exact (hloc l _ (hnear _ (hc' ⟨ht.1.le, ht.2.le⟩).1 l)).1
  have hvu : ∀ᵐ t : ℝ, t ∈ Ioo t₁ c → ∃ X : Layers h,
      (∀ l i j, HasDerivAt (fun s => diagLayers Q (fun _ => u s) l i j) (X l i j) t) ∧
      ∀ l, lay X l = sdir p (dec (Q l.succ) (gam L s (u t)) (Q l.castSucc)) := by
    filter_upwards [ae_Ioo_of_ae hu.1.ae_hasDerivAt ht₁ (b := c), ae_Ioo_of_ae (flow_iff_gflow.1 hu).2 ht₁ (b := c)]
      with t d1 d2 ht
    refine ⟨velocity (fun t => diagLayers Q fun _ => u t) t, d1 ht, fun l => ?_⟩
    rw [← hGd]
    refine flow_velocity hp1 (d2 ht l) ?_
    exact (hloc l _ (hnear _ (hc' ⟨ht.1.le, ht.2.le⟩).2.1 l)).1
  set Cm := ∑ l, C l with hCm
  have hCl : ∀ l, C l ≤ Cm := fun l => Finset.single_le_sum (f := C) (fun l _ => hC l) (Finset.mem_univ l)
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun l _ => hC l
  -- part (a): the off-diagonal blocks vanish
  have ha : ∀ t ∈ Icc t₁ c, conjL Q (W t) = W t := by
    have h2 := curve_zero (X := fun t => W t - conjL Q (W t)) (a := t₁) (b := c) (C := Cm * K)
      (fun l i j => by
        have := (hW.1.entry l i j).add (isAC_conjL (Q := Q) hW.1 l i j).neg
        simpa only [Pi.sub_apply, sub_eq_add_neg] using this) ht₁ hc1.le
      (by simp only [h1]; rw [hcx, sub_self]) (by
        filter_upwards [hvW] with t d ht
        obtain ⟨X, d1, d2⟩ := d ht
        refine ⟨X - conjL Q X, fun l i j => (d1 l i j).sub (hasDerivAt_conj (A := fun s => lay (W s) l) (A' := lay X l)
          _ _ (d1 l) i j), fun l => ?_⟩
        have hct := hc' ⟨ht.1.le, ht.2.le⟩
        have h3 := (hloc l _ (hnear _ hct.1 l)).2.1
        rw [← d2 l, ← grad_conjL hQ1 hMR] at h3
        have h4 := hlip (W t) (conjL Q (W t)) (hct.1.trans_le (min_le_left _ _)) (hct.2.2.trans_le (min_le_left _ _)) l
        calc nF (lay X l - refl (Q l.succ) * lay X l * refl (Q l.castSucc))
            ≤ C l * (K * ‖W t - conjL Q (W t)‖) := h3.trans (mul_le_mul_of_nonneg_left h4 (hC l))
          _ ≤ Cm * (K * ‖W t - conjL Q (W t)‖) := mul_le_mul_of_nonneg_right (hCl l) (by positivity)
          _ = _ := by ring)
    exact fun t ht => (sub_eq_zero.1 (h2 t ht)).symm
  -- parts (b) and (c)
  set c₃ := nF (cop (Q (Fin.last L))) * nF (cop (Q 0)) * nF (cop (Q 0)) with hc₃
  have hc₃0 : 0 ≤ c₃ := mul_nonneg (mul_nonneg (nF_nonneg _) (nF_nonneg _)) (nF_nonneg _)
  set c₄ := layF h * ∑ l : Fin L, nF (cop (Q l.castSucc)) with hc₄
  have hc₄0 : 0 ≤ c₄ := mul_nonneg (layF_nonneg h) (Finset.sum_nonneg fun _ _ => nF_nonneg _)
  have h2 := curve_zero (X := fun t => W t - diagLayers Q fun _ => u t) (a := t₁) (b := c)
    (C := Cm * K + Cm * (c₃ ^ e * c₄))
    (fun l i j => by
      have := (hW.1.entry l i j).add (hu.1.entry l i j).neg
      simpa only [Pi.sub_apply, sub_eq_add_neg] using this) ht₁ hc1.le
    (by simp only [h1]; exact sub_self _) (by
      filter_upwards [hvW, hvu] with t d d' ht
      obtain ⟨X, d1, d2⟩ := d ht
      obtain ⟨X', d3, d4⟩ := d' ht
      refine ⟨X - X', fun l i j => (d1 l i j).sub (d3 l i j), fun l => ?_⟩
      have hct := hc' ⟨ht.1.le, ht.2.le⟩
      have hat := ha t ⟨ht.1.le, ht.2.le⟩
      set D := ‖W t - diagLayers Q fun _ => u t‖ with hD
      have hD0 : 0 ≤ D := norm_nonneg _
      have hgc : refl (Q l.succ) * grad (res M 1 (W t)) (W t) l * refl (Q l.castSucc) = grad (res M 1 (W t)) (W t) l := by
        rw [← grad_conjL hQ1 hMR, hat]
      have h3 := (hloc l _ (hnear _ hct.1 l)).2.2 hgc (gam L s (u t)) (by
        have := hnear _ hct.2.1 l
        rwa [hGd] at this)
      have h4 := hlip (W t) (diagLayers Q fun _ => u t) (hct.1.trans_le (min_le_left _ _))
        (hct.2.1.trans_le (min_le_left _ _)) l
      rw [hGd] at h4
      have h5 := grad_block hL0 hQ1 hMc hat (b := c₄ * D) (fun l => by
        have h6 : lay (W t) l * cop (Q l.castSucc) = lay (W t - diagLayers Q fun _ => u t) l * cop (Q l.castSucc) := by
          change _ = (lay (W t) l - lay (diagLayers Q fun _ => u t) l) * _
          rw [Matrix.sub_mul, lay_diag_cop hQ1, sub_zero]
        rw [h6]
        refine (nF_mul _ _).trans ?_
        calc _ ≤ layF h * D * ∑ l : Fin L, nF (cop (Q l.castSucc)) :=
              mul_le_mul (nF_lay_le _ l) (Finset.single_le_sum (f := fun l : Fin L => nF (cop (Q l.castSucc)))
                (fun _ _ => nF_nonneg _) (Finset.mem_univ l)) (nF_nonneg _) (mul_nonneg (layF_nonneg h) hD0)
          _ = _ := by rw [hc₄]; ring) l
      have he0 : 0 ≤ e := by rw [he, hpL]; exact one_div_nonneg.2 (by linarith)
      have h7 : nF (cop (Q l.succ) * grad (res M 1 (W t)) (W t) l * cop (Q l.castSucc)) ^ e ≤ c₃ ^ e * (c₄ * D) := by
        refine (Real.rpow_le_rpow (nF_nonneg _) h5 he0).trans (le_of_eq ?_)
        rw [Real.mul_rpow hc₃0 (by positivity), ← Real.rpow_natCast (c₄ * D), ← Real.rpow_mul (by positivity)]
        have h8 : ((2 * L - 1 : ℕ) : ℝ) * e = 1 := by
          rw [he, hpL, Nat.cast_sub (by omega)]
          push_cast
          exact mul_one_div_cancel (by linarith)
        rw [h8, Real.rpow_one]
      change nF (lay X l - lay X' l) ≤ _
      rw [d2 l, d4 l]
      have hl := hC l
      have h9 : 0 ≤ c₃ ^ e * (c₄ * D) := by positivity
      calc _ ≤ C l * (K * D) + C l * (c₃ ^ e * (c₄ * D)) :=
            h3.trans (add_le_add (mul_le_mul_of_nonneg_left h4 hl) (mul_le_mul_of_nonneg_left h7 hl))
        _ ≤ Cm * (K * D) + Cm * (c₃ ^ e * (c₄ * D)) :=
            add_le_add (mul_le_mul_of_nonneg_right (hCl l) (by positivity)) (mul_le_mul_of_nonneg_right (hCl l) h9)
        _ = _ := by ring)
  exact ⟨c, hc1, fun t ht => sub_eq_zero.1 (h2 t ht)⟩

/-- **Theorem B4, uniqueness before the first completion.** Let `L ≥ 2`, `p = 2 L`, `w_i > 0`, and let `ε
> 0` be so small that `(ε w_i) ^ L < s_i` for all `i`. Then every solution of the flow from the aligned
balanced start `ε W̄` coincides with the aligned balanced solution up to the first time at which some
mode completes. -/
theorem unique_before_completion {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : p = 2 * L) (w : Fin r → ℝ) (hw : ∀ i, 0 < w i) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ i, (ε * w i) ^ L < s i) :
    ∀ (u : ℝ → Fin r → ℝ) (W : ℝ → Layers h), IsAlignedSolution p M Q ε w u → Flow p M W →
      W 0 = ε • diagLayers Q (fun _ => w) →
        ∀ T : ℝ, (∀ t ∈ Ico 0 T, ∀ i, modeFraction L s (u t) i < 1) →
          ∀ t ∈ Icc 0 T, W t = diagLayers Q (fun _ => u t) := by
  intro u W hu hW h0 T hT
  obtain ⟨hp1, -, hpL⟩ := two_L_facts hL hp
  have hL0 : 0 < L := by omega
  have hs := hM.2.2.2.1
  have hF := frame_of_aligned hM hQ
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp1)).ne'
  have hb := (aligned_bounds hL hp1 hs hF hu.1 fun i => by
    rw [hu.2]; exact ⟨mul_pos hε (hw i), hsmall i⟩).1
  have hσ : ∀ i, 0 < s i ^ (1 / (L : ℝ)) := fun i => Real.rpow_pos_of_pos (hs i) _
  have hσL : ∀ i, (s i ^ (1 / (L : ℝ))) ^ L = s i := fun i => by
    rw [one_div, Real.rpow_inv_natCast_pow (hs i).le hL0.ne']
  have hstart : W 0 = diagLayers Q fun _ => u 0 := by
    have h1 := (diagLin Q).map_smul ε fun _ => w
    rw [diagLin_apply, diagLin_apply] at h1
    rw [h0, ← h1, hu.2]
    rfl
  have hWc : ContinuousOn W (Icc 0 T) := (((flow_iff_gflow.1 hW).speed (coe_gt hp1)).continuousOn hp0).mono Icc_subset_Ici_self
  have huc : ContinuousOn (fun t => diagLayers Q fun _ => u t) (Icc 0 T) :=
    (((flow_iff_gflow.1 hu.1).speed (coe_gt hp1)).continuousOn hp0).mono Icc_subset_Ici_self
  have hclosed : IsClosed ({t | W t = diagLayers Q fun _ => u t} ∩ Icc 0 T) := by
    have := (hWc.prodMk huc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    rwa [inter_comm] at this
  refine hclosed.Icc_subset_of_forall_exists_gt hstart ?_
  rintro t₁ ⟨ht₁, ht₁'⟩ y hy
  obtain ⟨c, hc, h1⟩ := lemma9_local hL hr hM hQ hp hW hu.1 ht₁'.1 (fun i => ⟨(hb t₁ ht₁'.1 i).1, by
    have h2 := hT t₁ ht₁' i
    rw [modeFraction, div_lt_one (hσ i)] at h2
    have h3 := pow_lt_pow_left₀ h2 (hb t₁ ht₁'.1 i).1.le hL0.ne'
    rwa [hσL] at h3⟩) ht₁
  have hy' : t₁ < y := hy
  exact ⟨min c y, h1 _ ⟨(lt_min hc hy').le, min_le_left _ _⟩, lt_min hc hy', min_le_right _ _⟩

end

end SchattenPDeepLinearCriticalExponents
