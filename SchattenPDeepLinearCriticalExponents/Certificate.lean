/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import SchattenPDeepLinearCriticalExponents.SpeedLimit
public import SchattenPDeepLinearCriticalExponents.Gronwall

/-!
# The certificate B1

Theorem B1 of the written proof: for `L ≥ 2`, `p = 2 L`, `M ≠ 0`, a solution of the flow and a time
`t₀ ≥ 0` at which all layers are nonzero, a quantity that compares the growth of the alignment with
the speed limit is nondecreasing from `t₀` on. As long as the growth bound is at most `‖M‖_F`, this
bounds the distance of the product from the straight line.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem frob_self_eq_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frob A A = schatten 2 A ^ 2 := by
  rw [schatten_two, Real.sq_sqrt (frob_self_nonneg A)]

theorem grad_ne_zero_lay {R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : Layers h}
    (hf : frob R (net W) ≠ 0) (l : Fin L) : grad R W l ≠ 0 ∧ lay W l ≠ 0 := by
  constructor
  · intro h0
    apply hf
    rw [← frob_grad_lay R W l, h0, frob_zero_left]
  · intro h0
    apply hf
    rw [← frob_grad_lay R W l, h0, frob_zero_right]

/-- Used in the derivative of the certificate in Theorem B1. -/
theorem le_dnorm_grad {p : ℝ≥0∞} (hp : 1 < p) (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h)
    (l : Fin L) {τ : ℝ} (hτ : 0 < τ) (hW : schatten p (lay W l) ≤ τ) :
    frob R (net W) / τ ≤ dnorm p (grad R W l) := by
  rw [div_le_iff₀ hτ, ← frob_grad_lay R W l]
  exact (frob_le_mul hp _ _).trans (mul_le_mul_of_nonneg_left hW (dnorm_nonneg _ _))

theorem GFlow.mono_pot {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M c W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pot M c (W a) ≤ pot M c (W b) := by
  have h1 := hW.pot_sub hp ha hab
  have h2 : 0 ≤ ∫ s in a..b, rate p M c (W s) :=
    intervalIntegral.integral_nonneg hab fun s _ => rate_nonneg _ _ _ _
  linarith

theorem growthBound_pos {p : ℝ≥0∞} (hp : p ≠ 0) {W : ℝ → Layers h} {t₀ t : ℝ} (hne : ∀ l, W t₀ l ≠ 0)
    (ht : t₀ ≤ t) : 0 < growthBound p W t₀ t :=
  Finset.prod_pos fun l _ => by
    have : 0 < schatten p (lay (W t₀) l) := schatten_pos hp fun h0 => hne l h0
    change 0 < t - t₀ + schatten p (lay (W t₀) l)
    linarith

theorem Speed.net_le_growthBound (hL : 0 < L) {p : ℝ≥0} (hp : p = 2 * L) (hp1 : (1 : ℝ≥0∞) < p)
    {W : ℝ → Layers h} (hW : Speed p W) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    schatten 2 (net (W t)) ≤ growthBound p W t₀ t := by
  have h1 := schatten_net_le hL (zero_lt_one.trans hp1).ne' (W t)
  rw [two_L_div hL hp] at h1
  exact h1.trans (Finset.prod_le_prod₀ (fun _ _ => schatten_nonneg _ _) fun l _ => hW.schatten_le hp1 ht₀ ht l)

theorem contDiff_growthBound (p : ℝ≥0∞) (W : ℝ → Layers h) (t₀ : ℝ) :
    ContDiff ℝ 1 (growthBound p W t₀) := by
  unfold growthBound
  exact contDiff_prod fun l _ => by fun_prop

theorem hasDerivAt_growthBound {p : ℝ≥0∞} {W : ℝ → Layers h} {t₀ t : ℝ}
    (hpos : ∀ l, t - t₀ + schatten p (lay (W t₀) l) ≠ 0) :
    HasDerivAt (growthBound p W t₀)
      ((∑ l, (t - t₀ + schatten p (lay (W t₀) l))⁻¹) * growthBound p W t₀ t) t := by
  have h1 := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin L)))
    (f := fun l s => s - t₀ + schatten p (lay (W t₀) l)) (f' := fun _ => 1) (x := t)
    fun l _ => ((hasDerivAt_id t).sub_const t₀).add_const _
  refine h1.congr_deriv ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [growthBound, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), smul_eq_mul, mul_one]
  exact (inv_mul_cancel_left₀ (hpos l) _).symm

/-- **Theorem B1, the certificate.** Let `L ≥ 2`, `p = 2 L` and `M ≠ 0`, let `W` be any solution of the
flow, and let `t₀ ≥ 0` be a time at which all layers are nonzero. Then `Ψ(t) = (⟨M, P⟩ - ‖P‖_F²/2) / ρ(t)
+ ρ(t)/2` is nondecreasing on `[t₀, ∞)`, and as long as `ρ(t) ≤ ‖M‖_F`, the product is close to `ρ(t) M /
‖M‖_F`: the squared distance is at most `2 ρ(t)² (1 - J_{2L}(W(t₀)) / ‖M‖_F)`. -/
theorem certificate {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (p : ℝ≥0) (hp : p = 2 * L)
    (W : ℝ → Layers h) (hW : Flow p M W) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hne : ∀ l, W t₀ l ≠ 0) :
    MonotoneOn (fun t => (frob M (net (W t)) - schatten 2 (net (W t)) ^ 2 / 2) / growthBound p W t₀ t +
      growthBound p W t₀ t / 2) (Ici t₀) ∧
    ∀ t : ℝ, t₀ ≤ t → growthBound p W t₀ t ≤ schatten 2 M →
      schatten 2 (net (W t) - (growthBound p W t₀ t / schatten 2 M) • M) ^ 2 ≤
        2 * growthBound p W t₀ t ^ 2 * (1 - align p M (W t₀) / schatten 2 M) := by
  have hL0 : 0 < L := by omega
  have hp1 : (1 : ℝ≥0∞) < p := by
    rw [hp]; exact_mod_cast (by omega : 1 < 2 * L)
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hG := flow_iff_gflow.1 hW
  have hS := hG.speed hp1
  have hf : ∀ t, frob M (net (W t)) - schatten 2 (net (W t)) ^ 2 / 2 = pot M 1 (W t) := fun t => by
    rw [← frob_self_eq_sq, pot]; ring
  have hτ : ∀ t, t₀ ≤ t → ∀ l, 0 < t - t₀ + schatten p (lay (W t₀) l) := fun t ht l => by
    have : 0 < schatten p (lay (W t₀) l) := schatten_pos hp0 fun h0 => hne l h0
    linarith
  have hρ : ∀ t, t₀ ≤ t → 0 < growthBound p W t₀ t := fun t ht => growthBound_pos hp0 hne ht
  have hn : ∀ t, t₀ ≤ t → frob (net (W t)) (net (W t)) ≤ growthBound p W t₀ t ^ 2 := fun t ht => by
    rw [frob_self_eq_sq]
    exact pow_le_pow_left₀ (schatten_nonneg _ _) (hS.net_le_growthBound hL0 hp hp1 ht₀ ht) 2
  have hmono : MonotoneOn (fun t => pot M 1 (W t) / growthBound p W t₀ t + growthBound p W t₀ t / 2)
      (Ici t₀) := by
    intro a ha b hb hab
    have ha' : t₀ ≤ a := ha
    refine ac_mono (f := fun t => pot M 1 (W t) / growthBound p W t₀ t + growthBound p W t₀ t / 2) hab ?_ ?_
    · have h1 : AbsolutelyContinuousOnInterval (fun t => pot M 1 (W t)) a b :=
        (isAC_pot M 1 hW.1).on (ht₀.trans ha') hab
      have h2 : AbsolutelyContinuousOnInterval (fun t => (growthBound p W t₀ t)⁻¹) a b := by
        apply ContDiffOn.absolutelyContinuousOnInterval
        intro t ht
        rw [uIcc_of_le hab] at ht
        exact (contDiff_growthBound p W t₀).contDiffWithinAt.inv (hρ t (ha'.trans ht.1)).ne'
      have h3 : AbsolutelyContinuousOnInterval (fun t => growthBound p W t₀ t / 2) a b :=
        ((contDiff_growthBound p W t₀).div_const 2).contDiffOn.absolutelyContinuousOnInterval
      exact (h1.fun_mul h2).fun_add h3
    · filter_upwards [ae_Ioo_of_ae (hG.ae_hasDerivAt_pot hp1) (ht₀.trans ha') (b := b)] with t ht htab
      have hta : t₀ ≤ t := ha'.trans htab.1.le
      have h1 := ht htab
      have h2 := hasDerivAt_growthBound (p := p) (W := W) (t₀ := t₀) (t := t) fun l => (hτ t hta l).ne'
      refine ⟨_, (h1.div h2 (hρ t hta).ne').add (h2.div_const 2), ?_⟩
      set ρ := growthBound p W t₀ t
      set σ := ∑ l, (t - t₀ + schatten p (lay (W t₀) l))⁻¹
      have hσ : 0 ≤ σ := Finset.sum_nonneg fun l _ => (inv_pos.2 (hτ t hta l)).le
      have hr : frob (res M 1 (W t)) (net (W t)) * σ ≤ rate p M 1 (W t) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun l _ => le_dnorm_grad hp1 _ _ l (hτ t hta l) (hS.schatten_le hp1 ht₀ hta l)
      have hD : frob (res M 1 (W t)) (net (W t)) = pot M 1 (W t) - frob (net (W t)) (net (W t)) / 2 := by
        rw [res, frob_sub_left, frob_smul_left, pot]; ring
      have hρt := hρ t hta
      have hnt := hn t hta
      have e : (rate p M 1 (W t) * ρ - pot M 1 (W t) * (σ * ρ)) / ρ ^ 2 + σ * ρ / 2 =
          ((rate p M 1 (W t) - pot M 1 (W t) * σ) + σ * ρ ^ 2 / 2) / ρ := by field_simp
      rw [e]
      apply div_nonneg _ hρt.le
      rw [hD] at hr
      nlinarith
  refine ⟨by simpa only [hf] using hmono, fun t ht hle => ?_⟩
  have hm : 0 < schatten 2 M := schatten_pos (by norm_num) hM
  have h1 := hmono (Set.self_mem_Ici) (show t ∈ Ici t₀ from ht) ht
  have hρ₀ := hρ t₀ le_rfl
  have h2 : align p M (W t₀) = frob M (net (W t₀)) / growthBound p W t₀ t₀ := by
    rw [align, growthBound]; simp
  have h3 : align p M (W t₀) ≤ pot M 1 (W t) / growthBound p W t₀ t + growthBound p W t₀ t / 2 := by
    refine le_trans ?_ h1
    rw [h2]
    have := hn t₀ le_rfl
    simp only [pot]
    rw [div_add' _ _ _ hρ₀.ne']
    gcongr
    nlinarith
  rw [← frob_self_eq_sq, frob_sub_self, frob_smul_left, frob_smul_right, frob_smul_right, frob_self_eq_sq M,
    frob_comm (net (W t)) M]
  have hnt := hn t ht
  have hρt := hρ t ht
  set ρ := growthBound p W t₀ t
  set m := schatten 2 M
  set J := align p M (W t₀)
  have h4 : ρ * J - ρ ^ 2 / 2 + frob (net (W t)) (net (W t)) / 2 ≤ frob M (net (W t)) := by
    have h5 := mul_le_mul_of_nonneg_left h3 hρt.le
    have h6 : ρ * (pot M 1 (W t) / ρ + ρ / 2) = pot M 1 (W t) + ρ ^ 2 / 2 := by field_simp
    rw [h6, pot] at h5
    linarith
  set n := frob (net (W t)) (net (W t))
  set a := frob M (net (W t))
  have h7 : 0 ≤ (1 - ρ / m) * (ρ ^ 2 - n) :=
    mul_nonneg (sub_nonneg.2 ((div_le_one hm).2 hle)) (by linarith)
  have h8 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * (ρ / m) by positivity)
  have e1 : ρ / m * (ρ / m * m ^ 2) = ρ ^ 2 := by field_simp
  have e2 : 2 * (ρ / m) * (ρ * J - ρ ^ 2 / 2 + n / 2) =
    2 * ρ ^ 2 * (J / m) - ρ / m * ρ ^ 2 + ρ / m * n := by field_simp
  rw [e1]
  rw [e2] at h8
  nlinarith

end SchattenPDeepLinearCriticalExponents
