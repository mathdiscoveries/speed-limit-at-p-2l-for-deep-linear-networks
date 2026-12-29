/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.GapScalar
public import SchattenPDeepLinearCriticalExponents.Sensitivity

/-!
# The steepest direction near a gradient of smaller rank

For `p > 2` and two matrices with norms in a fixed interval `[c, R]`, `c > 0`, whose singular values
avoid an interval `(ε, μ)`: the part of the difference of the steepest directions outside the range
of the projector below the gap has a Lipschitz bound; and inside this range the steepest direction
is strongly monotone, up to a multiple of the squared distance, if `ε` and the distance are small.
These are the parts of Section 5.1 of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {m n : ℕ}

theorem sfun_one (y : Matrix (Fin m) (Fin n) ℝ) : sfun (fun x => x ^ (1 : ℝ)) y = y := by
  conv_rhs => rw [← svd_eq y]
  unfold sfun
  congr 1
  funext i
  exact Real.rpow_one _

/-- The parts below the gap of two neighbours, in terms of the monotonicity of the power. This is the main step of (5.3);
the coupling of two singular value decompositions replaces the derivative of `φ`. -/
theorem small_parts_le {μ e ε : ℝ} (hμ : 0 < μ) (he : 0 < e) (he1 : e < 1) (hε : 0 ≤ ε) (hεμ : ε ≤ μ / 2)
    {y y' : Matrix (Fin m) (Fin n) ℝ} (hy : Gapped ε μ y) (hy' : Gapped ε μ y') :
    nF (sfun (smallPart 1 μ) y - sfun (smallPart 1 μ) y') ^ 2 ≤
      ε ^ (1 - e) / e * frob (y - y') (sfun (fun x => x ^ e) y - sfun (fun x => x ^ e) y') +
        4 * ε ^ 2 / μ ^ 2 * nF (y - y') ^ 2 := by
  have hc : Coupled (svdU y) (svdV y) (svdU y') (svdV y') := ⟨svdU_orth _, svdV_orth _, svdU_orth _, svdV_orth _⟩
  set κ := ε ^ (1 - e) / e with hκ
  set τ := 4 * ε ^ 2 / μ ^ 2 with hτ
  set a : Fin (svdK y) → ℝ := fun i => sval y i with ha
  set b : Fin (svdK y') → ℝ := fun i => sval y' i with hb
  have ha0 : ∀ i, 0 ≤ a i := fun i => sval_nonneg _ _
  have hb0 : ∀ j, 0 ≤ b j := fun j => sval_nonneg _ _
  have h1 := hc.frob_sub (fun i => smallPart 1 μ (a i)) (fun i => smallPart 1 μ (a i)) (fun j => smallPart 1 μ (b j))
    (fun j => smallPart 1 μ (b j))
  have h2 := hc.frob_sub a (fun i => a i ^ e) b (fun j => b j ^ e)
  have h3 := hc.frob_sub a a b b
  have e1 : frob (y - y') (sfun (fun x => x ^ e) y - sfun (fun x => x ^ e) y') =
      frob (dec (svdU y) a (svdV y) - dec (svdU y') b (svdV y'))
        (dec (svdU y) (fun i => a i ^ e) (svdV y) - dec (svdU y') (fun j => b j ^ e) (svdV y')) := by
    rw [svd_eq, svd_eq]; rfl
  have e2 : frob (y - y') (y - y') = frob (dec (svdU y) a (svdV y) - dec (svdU y') b (svdV y'))
        (dec (svdU y) a (svdV y) - dec (svdU y') b (svdV y')) := by
    rw [svd_eq, svd_eq]
  have e3 : frob (sfun (smallPart 1 μ) y - sfun (smallPart 1 μ) y') (sfun (smallPart 1 μ) y - sfun (smallPart 1 μ) y') =
      frob (dec (svdU y) (fun i => smallPart 1 μ (a i)) (svdV y) - dec (svdU y') (fun j => smallPart 1 μ (b j)) (svdV y'))
        (dec (svdU y) (fun i => smallPart 1 μ (a i)) (svdV y) - dec (svdU y') (fun j => smallPart 1 μ (b j)) (svdV y')) := rfl
  have hs := fun i j => small_scalar hμ he he1 hε hεμ (ha0 i) (hb0 j) (hy i) (hy' j)
  have hsa := fun i => (small_scalar hμ he he1 hε hεμ (ha0 i) (ha0 i) (hy i) (hy i)).2.2
  have hsb := fun j => (small_scalar hμ he he1 hε hεμ (hb0 j) (hb0 j) (hy' j) (hy' j)).2.2
  rw [nF_sq, nF_sq, e1, e2, e3, h1, h2, h3]
  set P := wpos (svdU y) (svdV y) (svdU y') (svdV y') with hP
  set N := wneg (svdU y) (svdV y) (svdU y') (svdV y') with hN
  set d := rowDefect (svdU y) (svdV y) (svdU y') (svdV y') with hd
  set d' := colDefect (svdU y) (svdV y) (svdU y') (svdV y') with hd'
  have f1 : ∑ i, ∑ j, ((smallPart 1 μ (a i) - smallPart 1 μ (b j)) * (smallPart 1 μ (a i) - smallPart 1 μ (b j)) * P i j +
      (smallPart 1 μ (a i) + smallPart 1 μ (b j)) * (smallPart 1 μ (a i) + smallPart 1 μ (b j)) * N i j) ≤
      κ * ∑ i, ∑ j, ((a i - b j) * (a i ^ e - b j ^ e) * P i j + (a i + b j) * (a i ^ e + b j ^ e) * N i j) +
      τ * ∑ i, ∑ j, ((a i - b j) * (a i - b j) * P i j + (a i + b j) * (a i + b j) * N i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have g1 := mul_le_mul_of_nonneg_right (hs i j).1 (wpos_nonneg (U := svdU y) (V := svdV y) (U' := svdU y') (V' := svdV y') i j)
    have g2 := mul_le_mul_of_nonneg_right (hs i j).2.1 (wneg_nonneg (U := svdU y) (V := svdV y) (U' := svdU y') (V' := svdV y') i j)
    rw [← hP] at g1
    rw [← hN] at g2
    linarith
  have f2 : ∑ i, smallPart 1 μ (a i) * smallPart 1 μ (a i) * d i ≤ κ * ∑ i, a i * a i ^ e * d i + τ * ∑ i, a i * a i * d i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have g1 := mul_le_mul_of_nonneg_right (hsa i) (hc.rowDefect_nonneg i)
    rw [← hd] at g1
    linarith
  have f3 : ∑ j, smallPart 1 μ (b j) * smallPart 1 μ (b j) * d' j ≤ κ * ∑ j, b j * b j ^ e * d' j + τ * ∑ j, b j * b j * d' j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have g1 := mul_le_mul_of_nonneg_right (hsb i) (hc.colDefect_nonneg i)
    rw [← hd'] at g1
    linarith
  linarith

theorem power_monotone {e : ℝ} (he0 : 0 < e) (y y' : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frob (y - y') (sfun (fun x => x ^ e) y - sfun (fun x => x ^ e) y') := by
  have hc' : Coupled (svdU y) (svdV y) (svdU y') (svdV y') := ⟨svdU_orth _, svdV_orth _, svdU_orth _, svdV_orth _⟩
  have q := hc'.frob_sub_le (a := 0) (c := 0) (b := 0) (d := 0) (a' := fun i => sval y i) (c' := fun i => sval y i ^ e)
    (b' := fun i => sval y' i) (d' := fun i => sval y' i ^ e)
    (fun i j => by
      have ha := sval_nonneg y i
      have hb := sval_nonneg y' j
      simp only [Pi.zero_apply, sub_zero, mul_zero]
      rcases le_total (sval y i) (sval y' j) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (Real.rpow_le_rpow ha h he0.le))
      · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.rpow_le_rpow hb h he0.le)))
    (fun i j => by
      simp only [Pi.zero_apply, add_zero, mul_zero]
      exact mul_nonneg (add_nonneg (sval_nonneg _ _) (sval_nonneg _ _))
        (add_nonneg (Real.rpow_nonneg (sval_nonneg _ _) _) (Real.rpow_nonneg (sval_nonneg _ _) _)))
    (fun i => by simpa using mul_nonneg (sval_nonneg y i) (Real.rpow_nonneg (sval_nonneg y i) e))
    (fun i => by simpa using mul_nonneg (sval_nonneg y' i) (Real.rpow_nonneg (sval_nonneg y' i) e))
  have z0 : ∀ {k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ), dec U 0 V = 0 := fun U V => by
    rw [dec, Matrix.diagonal_zero', Matrix.mul_zero, Matrix.zero_mul]
  rw [z0, z0, sub_zero, frob_zero_left, svd_eq, svd_eq] at q
  exact q

/-- The normalising factor in `offdiag_sens` and `coercive`. -/
theorem norm_factor {p : ℝ≥0} (hp : 1 < p) {c : ℝ} (hc : 0 < c) (R : ℝ) : ∃ ν₀ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ y y' : Matrix (Fin m) (Fin n) ℝ, c ≤ nF y → nF y ≤ R → c ≤ nF y' → nF y' ≤ R →
      (ν₀ ≤ (dnorm p y ^ (1 / ((p : ℝ) - 1)))⁻¹ ∧ (dnorm p y ^ (1 / ((p : ℝ) - 1)))⁻¹ ≤ C) ∧
      |(dnorm p y ^ (1 / ((p : ℝ) - 1)))⁻¹ - (dnorm p y' ^ (1 / ((p : ℝ) - 1)))⁻¹| ≤ C * nF (y - y') := by
  rcases lt_or_ge R c with hRc | hcR
  · exact ⟨1, one_pos, 0, le_rfl, fun y y' h1 h2 => absurd (h1.trans h2) (not_le.2 hRc)⟩
  have hp1 := coe_gt hp
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp
  set e : ℝ := 1 / ((p : ℝ) - 1) with he
  have he0 : 0 < e := one_div_pos.2 (by linarith)
  set B : ℝ := √(m * n * n) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set c1 : ℝ := c / (n + 1) with hc1
  have hc1p : 0 < c1 := by positivity
  set R1 := B * R + 1 with hR1
  have hR0 : 0 < R := hc.trans_le hcR
  have hR1p : 0 < R1 := by positivity
  obtain ⟨C2, hC2, h2⟩ := rpow_lip_above he0 hc1p R1
  have hb : ∀ y : Matrix (Fin m) (Fin n) ℝ, c ≤ nF y → nF y ≤ R → c1 ≤ dnorm p y ∧ dnorm p y ≤ R1 := fun y h1 h3 => by
    refine ⟨?_, ?_⟩
    · rw [hc1, div_le_iff₀ (by positivity), mul_comm]
      exact h1.trans (nF_le_dnorm hp1 y)
    · exact ((dnorm_le_nF hp1 y).trans (mul_le_mul_of_nonneg_left h3 hB0)).trans (by linarith)
  have hc1e : 0 < c1 ^ e := Real.rpow_pos_of_pos hc1p _
  refine ⟨(R1 ^ e)⁻¹, by positivity, (c1 ^ e)⁻¹ + (c1 ^ e)⁻¹ * (c1 ^ e)⁻¹ * (C2 * B), by positivity,
    fun y y' h1 h3 h4 h5 => ?_⟩
  obtain ⟨g1, g2⟩ := hb y h1 h3
  obtain ⟨g3, g4⟩ := hb y' h4 h5
  have hD : c1 ^ e ≤ dnorm p y ^ e := Real.rpow_le_rpow hc1p.le g1 he0.le
  have hD' : c1 ^ e ≤ dnorm p y' ^ e := Real.rpow_le_rpow hc1p.le g3 he0.le
  have hi : (dnorm p y ^ e)⁻¹ ≤ (c1 ^ e)⁻¹ := inv_anti₀ hc1e hD
  have hi' : (dnorm p y' ^ e)⁻¹ ≤ (c1 ^ e)⁻¹ := inv_anti₀ hc1e hD'
  have hpos := hc1e.trans_le hD
  have hpos' := hc1e.trans_le hD'
  have hy0 := nF_nonneg (y - y')
  refine ⟨⟨inv_anti₀ hpos (Real.rpow_le_rpow (hc1p.le.trans g1) g2 he0.le), hi.trans (le_add_of_nonneg_right (by positivity))⟩, ?_⟩
  have h6 : (dnorm p y ^ e)⁻¹ - (dnorm p y' ^ e)⁻¹ =
      (dnorm p y ^ e)⁻¹ * (dnorm p y' ^ e)⁻¹ * (dnorm p y' ^ e - dnorm p y ^ e) := by field_simp
  rw [h6, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  have h7 := (h2 _ _ g1 g2 (hc1p.le.trans g3) g4).trans (mul_le_mul_of_nonneg_left (abs_dnorm_sub_le hp1 y y') hC2)
  calc _ ≤ (c1 ^ e)⁻¹ * (c1 ^ e)⁻¹ * (C2 * (B * nF (y - y'))) :=
        mul_le_mul (mul_le_mul hi hi' (inv_nonneg.2 hpos'.le) (by positivity)) h7 (abs_nonneg _) (by positivity)
    _ ≤ _ := by
        have : 0 ≤ (c1 ^ e)⁻¹ * nF (y - y') := by positivity
        nlinarith

theorem abs_part_le {e μ R x : ℝ} (he : 0 < e) (hx : 0 ≤ x) (hxR : x ≤ R) :
    |bigPart e μ x| ≤ R ^ e ∧ |smallPart e μ x| ≤ R ^ e := by
  have h1 : 0 ≤ x ^ e := Real.rpow_nonneg hx _
  have h2 : x ^ e ≤ R ^ e := Real.rpow_le_rpow hx hxR he.le
  have h3 := cut_nonneg μ x
  have h4 := cut_le_one μ x
  rw [bigPart_eq, smallPart_eq, abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg h1 (by linarith))]
  exact ⟨(mul_le_of_le_one_right h1 h4).trans h2, (mul_le_of_le_one_right h1 (by linarith)).trans h2⟩

/-- This replaces parts (i) and (ii) of Section 5.1. -/
theorem offdiag_sens {p : ℝ≥0} (hp : 2 < p) {μ : ℝ} (hμ : 0 < μ) {c : ℝ} (hc : 0 < c) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y y' : Matrix (Fin m) (Fin n) ℝ, Gapped (μ / 2) μ y → Gapped (μ / 2) μ y' → c ≤ nF y → nF y ≤ R → c ≤ nF y' →
      nF y' ≤ R → nF ((sdir p y - sdir p y') - Pp μ y (sdir p y - sdir p y')) ≤ C * nF (y - y') := by
  rcases lt_or_ge R c with hRc | hcR
  · exact ⟨0, le_rfl, fun y y' _ _ h1 h2 => absurd (h1.trans h2) (not_le.2 hRc)⟩
  have hp' : 1 < p := lt_trans (by norm_num) hp
  have hpr : (2 : ℝ) < p := by exact_mod_cast hp
  have hR0 : 0 < R := hc.trans_le hcR
  set e : ℝ := 1 / ((p : ℝ) - 1) with he
  have he0 : 0 < e := one_div_pos.2 (by linarith)
  have he1 : e ≤ 1 := by rw [he, div_le_one (by linarith)]; linarith
  obtain ⟨ν₀, hν₀, C1, hC1, hν⟩ := norm_factor (m := m) (n := n) hp' hc R
  set S := √n * R ^ e with hS
  have hS0 : 0 ≤ S := by positivity
  set Kb := 5 * (μ / 2) ^ (e - 1) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  set B := projB m n with hB
  have hB0 : 0 ≤ B := (projB_pos m n).le
  set K := projK n μ with hK
  have hK0 : 0 ≤ K := projK_nonneg n hμ
  refine ⟨C1 * Kb + C1 * S + C1 * (B ^ 2 * Kb) + C1 * (2 * B * K * S), by positivity, fun y y' hy hy' h1 h2 h3 h4 => ?_⟩
  obtain ⟨⟨n1, n2⟩, n3⟩ := hν y y' h1 h2 h3 h4
  obtain ⟨⟨n4, n5⟩, -⟩ := hν y' y h3 h4 h1 h2
  set ν := (dnorm p y ^ e)⁻¹ with hνd
  set ν' := (dnorm p y' ^ e)⁻¹ with hν'd
  set b := sfun (bigPart e μ) y with hb
  set b' := sfun (bigPart e μ) y' with hb'
  set t := sfun (smallPart e μ) y with ht
  set t' := sfun (smallPart e μ) y' with ht'
  have hD := nF_nonneg (y - y')
  have e1 : sdir p y = ν • (b + t) := by rw [sdir_eq hp' y, sfun_split]
  have e2 : sdir p y' = ν' • (b' + t') := by rw [sdir_eq hp' y', sfun_split]
  have z1 : Pp μ y b = 0 := by rw [Pp, Lp_big hμ hy, Matrix.zero_mul]
  have z2 : Pp μ y t = t := Pp_small hμ hy e
  have z3 : Pp μ y' t' = t' := Pp_small hμ hy' e
  have key : (sdir p y - sdir p y') - Pp μ y (sdir p y - sdir p y') =
      ν • (b - b') + (ν - ν') • b' + ν' • Pp μ y (b' - b) + ν' • (Pp μ y t' - Pp μ y' t') := by
    rw [e1, e2, Pp_sub, Pp_smul, Pp_smul, Pp_add, Pp_add, Pp_sub, z1, z2, z3]
    simp only [smul_add, smul_sub, sub_smul, zero_add, sub_zero]
    abel
  have l1 : nF (b - b') ≤ Kb * nF (y - y') :=
    sfun_lipschitz (bigPart_zero he0) hKb0 (fun a b ha hb => bigPart_lipschitz he0 he1 hμ a b ha hb) y y'
  have l2 : nF b' ≤ S := nF_sfun_le (by positivity) fun i => (abs_part_le he0 (sval_nonneg _ _) ((sval_le_nF _ _).trans h4)).1
  have l3 : nF t' ≤ S := nF_sfun_le (by positivity) fun i => (abs_part_le he0 (sval_nonneg _ _) ((sval_le_nF _ _).trans h4)).2
  have hν0 : 0 ≤ ν := hν₀.le.trans n1
  have hν'0 : 0 ≤ ν' := hν₀.le.trans n4
  rw [key]
  have k1 : nF (ν • (b - b')) ≤ C1 * (Kb * nF (y - y')) := by
    rw [nF_smul, abs_of_nonneg hν0]; exact mul_le_mul n2 l1 (nF_nonneg _) hC1
  have k2 : nF ((ν - ν') • b') ≤ C1 * nF (y - y') * S := by
    rw [nF_smul]; exact mul_le_mul n3 l2 (nF_nonneg _) (by positivity)
  have k3 : nF (ν' • Pp μ y (b' - b)) ≤ C1 * (B ^ 2 * (Kb * nF (y - y'))) := by
    rw [nF_smul, abs_of_nonneg hν'0]
    refine mul_le_mul n5 ((nF_Pp _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (nF_nonneg _) hC1
    rw [nF_sub_comm]; exact l1
  have k4 : nF (ν' • (Pp μ y t' - Pp μ y' t')) ≤ C1 * (2 * B * K * nF (y - y') * S) := by
    rw [nF_smul, abs_of_nonneg hν'0]
    exact mul_le_mul n5 ((Pp_lipschitz hμ _ _ _).trans (mul_le_mul_of_nonneg_left l3 (by positivity))) (nF_nonneg _) hC1
  have j1 := nF_add (ν • (b - b') + (ν - ν') • b' + ν' • Pp μ y (b' - b)) (ν' • (Pp μ y t' - Pp μ y' t'))
  have j2 := nF_add (ν • (b - b') + (ν - ν') • b') (ν' • Pp μ y (b' - b))
  have j3 := nF_add (ν • (b - b')) ((ν - ν') • b')
  linarith

/-- **The strong monotonicity (5.3)**, with the constant `1 / η` in place of `Λ`. This uses `p > 2`. -/
theorem coercive {p : ℝ≥0} (hp : 2 < p) {μ : ℝ} (hμ : 0 < μ) {c : ℝ} (hc : 0 < c) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ μ / 2 ∧ ∃ ρ > (0 : ℝ), ∀ y y' : Matrix (Fin m) (Fin n) ℝ, Gapped ε μ y →
      Gapped ε μ y' → c ≤ nF y → nF y ≤ R → c ≤ nF y' → nF y' ≤ R → nF (y - y') ≤ ρ →
      nF (Pp μ y (y - y')) ^ 2 ≤ η * (frob (y - y') (sdir p y - sdir p y') + C * nF (y - y') ^ 2) := by
  rcases lt_or_ge R c with hRc | hcR
  · exact ⟨0, le_rfl, fun η _ => ⟨μ / 2, by positivity, le_rfl, 1, one_pos,
      fun y y' _ _ h1 h2 => absurd (h1.trans h2) (not_le.2 hRc)⟩⟩
  have hp' : 1 < p := lt_trans (by norm_num) hp
  have hpr : (2 : ℝ) < p := by exact_mod_cast hp
  have hR0 : 0 < R := hc.trans_le hcR
  set e : ℝ := 1 / ((p : ℝ) - 1) with he
  have he0 : 0 < e := one_div_pos.2 (by linarith)
  have he1 : e < 1 := by rw [he, div_lt_one (by linarith)]; linarith
  obtain ⟨ν₀, hν₀, C1, hC1, hν⟩ := norm_factor (m := m) (n := n) hp' hc R
  set S := √n * R ^ e with hS
  have hS0 : 0 ≤ S := by positivity
  set B := projB m n with hB
  have hB0 : 0 < B := projB_pos m n
  set K := projK n μ with hK
  have hK0 : 0 ≤ K := projK_nonneg n hμ
  set S1 := √n * R ^ (1 : ℝ) with hS1
  have hS10 : 0 ≤ S1 := by positivity
  refine ⟨C1 * S + 1, by positivity, fun η hη => ?_⟩
  -- the choice of the size of the small singular values
  have hκ : Tendsto (fun ε : ℝ => 2 * B ^ 4 * (ε ^ (1 - e) / e) / ν₀) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun ε : ℝ => 2 * B ^ 4 * (ε ^ (1 - e) / e) / ν₀) 0 :=
      ((((Real.continuousAt_rpow_const _ _ (Or.inr (sub_nonneg.2 he1.le))).div_const _).const_mul _).div_const _)
    have h2 := h1.tendsto
    simp only [Real.zero_rpow (by linarith : 1 - e ≠ 0), zero_div, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hτ : Tendsto (fun ε : ℝ => 2 * B ^ 4 * (4 * ε ^ 2 / μ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun ε : ℝ => 2 * B ^ 4 * (4 * ε ^ 2 / μ ^ 2) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨⟨hε1, hε2⟩, hε3⟩, hε0⟩ := (((hκ.eventually (ge_mem_nhds hη)).and (hτ.eventually (ge_mem_nhds (half_pos hη)))).and
    (nhdsWithin_le_nhds (ge_mem_nhds (half_pos hμ))) |>.and self_mem_nhdsWithin).exists
  have hε0' : 0 < ε := hε0
  -- the choice of the distance
  have hr : Tendsto (fun ρ : ℝ => 2 * (K ^ 2 * S1) ^ 2 * ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun ρ : ℝ => 2 * (K ^ 2 * S1) ^ 2 * ρ ^ 2 := by fun_prop
    have h2 := h1.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨ρ, hρ1, hρ0⟩ := ((hr.eventually (ge_mem_nhds (half_pos hη))).and self_mem_nhdsWithin).exists
  have hρ0' : 0 < ρ := hρ0
  refine ⟨ε, hε0', hε3, ρ, hρ0', fun y y' hy hy' h1 h2 h3 h4 hyρ => ?_⟩
  obtain ⟨⟨n1, n2⟩, n3⟩ := hν y y' h1 h2 h3 h4
  set ν := (dnorm p y ^ e)⁻¹ with hνd
  set ν' := (dnorm p y' ^ e)⁻¹ with hν'd
  set D := nF (y - y') with hD
  have hD0 : 0 ≤ D := nF_nonneg _
  set X := frob (y - y') (sfun (fun x => x ^ e) y - sfun (fun x => x ^ e) y') with hX
  -- the normalised direction
  have a1 : ν * X ≤ frob (y - y') (sdir p y - sdir p y') + C1 * S * D ^ 2 := by
    have b1 : sdir p y - sdir p y' = ν • (sfun (fun x => x ^ e) y - sfun (fun x => x ^ e) y') +
        (ν - ν') • sfun (fun x => x ^ e) y' := by
      rw [sdir_eq hp' y, sdir_eq hp' y', smul_sub, sub_smul]; abel
    have b2 : nF (sfun (fun x => x ^ e) y') ≤ S := nF_sfun_le (by positivity) fun i => by
      rw [abs_of_nonneg (Real.rpow_nonneg (sval_nonneg _ _) _)]
      exact Real.rpow_le_rpow (sval_nonneg _ _) ((sval_le_nF _ _).trans h4) he0.le
    have b3 : |frob (y - y') (sfun (fun x => x ^ e) y')| ≤ D * S := by
      refine abs_le.2 ⟨?_, (frob_le_nF _ _).trans (mul_le_mul_of_nonneg_left b2 hD0)⟩
      have b4 := (frob_le_nF (-(y - y')) (sfun (fun x => x ^ e) y')).trans
        (mul_le_mul_of_nonneg_left b2 (nF_nonneg _))
      rw [frob_neg_left, neg_sub, nF_sub_comm] at b4
      linarith
    rw [b1, frob_add_right, frob_smul_right, frob_smul_right]
    have b5 : |(ν - ν') * frob (y - y') (sfun (fun x => x ^ e) y')| ≤ C1 * D * (D * S) := by
      rw [abs_mul]; exact mul_le_mul n3 b3 (abs_nonneg _) (by positivity)
    have b6 := (abs_le.1 b5).1
    have b7 : C1 * D * (D * S) = C1 * S * D ^ 2 := by ring
    rw [b7] at b6
    linarith
  -- the projection sees the small parts and a second order term
  have a2 := small_parts_le hμ he0 he1 hε0'.le hε3 hy hy'
  have hX0 : 0 ≤ X := power_monotone he0 y y'
  have hy1 : y = sfun (bigPart 1 μ) y + sfun (smallPart 1 μ) y := by rw [← sfun_split, sfun_one]
  have hy1' : y' = sfun (bigPart 1 μ) y' + sfun (smallPart 1 μ) y' := by rw [← sfun_split, sfun_one]
  have hG := hy.mono hε3
  have hG' := hy'.mono hε3
  have a3 : Pp μ y (y - y') = Pp μ y (sfun (smallPart 1 μ) y - sfun (smallPart 1 μ) y') - Pp μ y (sfun (bigPart 1 μ) y') := by
    have z1 : Pp μ y (sfun (bigPart 1 μ) y) = 0 := by rw [Pp, Lp_big hμ hG, Matrix.zero_mul]
    conv_lhs => rw [Pp_sub, congrArg (Pp μ y) hy1, congrArg (Pp μ y) hy1', Pp_add, Pp_add, z1, zero_add]
    rw [Pp_sub]; abel
  have a4 := nF_Pp μ y (sfun (smallPart 1 μ) y - sfun (smallPart 1 μ) y')
  have a5 : nF (Pp μ y (sfun (bigPart 1 μ) y')) ≤ K ^ 2 * S1 * D ^ 2 := by
    refine (Pp_big_le hμ hG' 1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
    exact nF_sfun_le (by positivity) fun i => (abs_part_le one_pos (sval_nonneg _ _) ((sval_le_nF _ _).trans h4)).1
  set T := nF (sfun (smallPart 1 μ) y - sfun (smallPart 1 μ) y') with hT
  have hT0 : 0 ≤ T := nF_nonneg _
  have a6 : nF (Pp μ y (y - y')) ≤ B ^ 2 * T + K ^ 2 * S1 * D ^ 2 := by
    rw [a3]; exact (nF_sub _ _).trans (add_le_add a4 a5)
  have a7 : nF (Pp μ y (y - y')) ^ 2 ≤ 2 * B ^ 4 * T ^ 2 + 2 * (K ^ 2 * S1) ^ 2 * D ^ 2 * D ^ 2 := by
    have h7 := pow_le_pow_left₀ (nF_nonneg _) a6 2
    have h8 := sq_nonneg (B ^ 2 * T - K ^ 2 * S1 * D ^ 2)
    refine h7.trans ?_
    have h9 : 2 * B ^ 4 * T ^ 2 + 2 * (K ^ 2 * S1) ^ 2 * D ^ 2 * D ^ 2 - (B ^ 2 * T + K ^ 2 * S1 * D ^ 2) ^ 2 =
        (B ^ 2 * T - K ^ 2 * S1 * D ^ 2) ^ 2 := by ring
    linarith
  have a8 : 2 * (K ^ 2 * S1) ^ 2 * D ^ 2 * D ^ 2 ≤ η / 2 * D ^ 2 := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hρ1) (sq_nonneg D)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hyρ 2) (by positivity)
  have a9 : 2 * B ^ 4 * T ^ 2 ≤ η * (ν * X) + η / 2 * D ^ 2 := by
    have c1 : 2 * B ^ 4 * (ε ^ (1 - e) / e) * X ≤ η * (ν * X) := by
      have c2 : 2 * B ^ 4 * (ε ^ (1 - e) / e) ≤ η * ν₀ := (div_le_iff₀ hν₀).1 hε1
      calc _ ≤ η * ν₀ * X := mul_le_mul_of_nonneg_right c2 hX0
        _ ≤ η * ν * X := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n1 hη.le) hX0
        _ = _ := by ring
    have c3 : 2 * B ^ 4 * (4 * ε ^ 2 / μ ^ 2) * D ^ 2 ≤ η / 2 * D ^ 2 := mul_le_mul_of_nonneg_right hε2 (sq_nonneg D)
    have c4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 * B ^ 4 by positivity)
    linarith
  have a10 := mul_le_mul_of_nonneg_left a1 hη.le
  linarith

end SchattenPDeepLinearCriticalExponents
