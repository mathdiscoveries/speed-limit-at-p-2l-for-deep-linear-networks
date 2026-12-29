/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SchattenPDeepLinearCriticalExponents.SdirLocal
public import SchattenPDeepLinearCriticalExponents.Sweep

/-!
# Sensitivity

How much the steepest direction changes between two matrices of which the second has at most the
rank of the first, in terms of the smallest nonzero singular value of the first one.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {m n : ℕ}

theorem rpow_diff_le {e σ a b : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hσ : 0 < σ) (ha : σ ≤ a) (hb : 0 ≤ b) :
    |a ^ e - b ^ e| ≤ σ ^ (e - 1) * |a - b| := by
  have key : ∀ x y : ℝ, σ ≤ x → 0 ≤ y → y ≤ x → x ^ e - y ^ e ≤ σ ^ (e - 1) * (x - y) := by
    intro x y hx hy hyx
    have hx0 : 0 < x := hσ.trans_le hx
    have h1 : y / x ≤ (y / x) ^ e := by
      have h2 := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hy hx0.le) ((div_le_one hx0).2 hyx) he.le he1
      rwa [Real.rpow_one] at h2
    have h3 : x ^ e = x ^ (e - 1) * x := by rw [Real.rpow_sub_one hx0.ne']; field_simp
    have h4 : y ^ e = x ^ e * (y / x) ^ e := by
      rw [Real.div_rpow hy hx0.le]; field_simp
    have h5 : x ^ (e - 1) ≤ σ ^ (e - 1) := Real.rpow_le_rpow_of_nonpos hσ hx (by linarith)
    calc x ^ e - y ^ e = x ^ e * (1 - (y / x) ^ e) := by rw [h4]; ring
      _ ≤ x ^ e * (1 - y / x) := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0.le _)
      _ = x ^ (e - 1) * (x - y) := by rw [h3]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by linarith)
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb h he.le)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key a b ha hb h
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (hσ.le.trans ha) h he.le)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key b a (ha.trans h) (hσ.le.trans ha) h

theorem rpow_le_lin {e σ a : ℝ} (he1 : e ≤ 1) (hσ : 0 < σ) (ha : σ ≤ a) : a ^ e ≤ σ ^ (e - 1) * a := by
  have hx0 : 0 < a := hσ.trans_le ha
  have h3 : a ^ e = a ^ (e - 1) * a := by rw [Real.rpow_sub_one hx0.ne']; field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hσ ha (by linarith)) hx0.le

/-- This replaces the analyticity of `Φ_p` along matrices of constant rank in Section 4. -/
theorem power_sens {e σ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hσ : 0 < σ) {G G' : Matrix (Fin m) (Fin n) ℝ}
    (hr : svdK G' ≤ svdK G) (hG : ∀ i, i < svdK G → σ ≤ sval G i) :
    nF (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) G') ≤ 2 * σ ^ (e - 1) * nF (G - G') := by
  have hc : Coupled (svdU G) (svdV G) (svdU G') (svdV G') := ⟨svdU_orth _, svdV_orth _, svdU_orth _, svdV_orth _⟩
  set κ := σ ^ (e - 1) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hσ _
  have hκσ : κ * σ = σ ^ e := by rw [hκ, Real.rpow_sub_one hσ.ne']; field_simp
  set a : Fin (svdK G) → ℝ := fun i => sval G i with ha
  set b : Fin (svdK G') → ℝ := fun i => sval G' i with hb
  have ha1 : ∀ i, σ ≤ a i := fun i => hG i i.2
  have hb0 : ∀ j, 0 ≤ b j := fun j => sval_nonneg _ _
  set d := rowDefect (svdU G) (svdV G) (svdU G') (svdV G') with hd
  set d' := colDefect (svdU G) (svdV G) (svdU G') (svdV G') with hd'
  have hd0 : ∀ i, 0 ≤ d i := hc.rowDefect_nonneg
  have hd'0 : ∀ i, 0 ≤ d' i := hc.colDefect_nonneg
  have hdd : ∑ j, d' j ≤ ∑ i, d i := by
    have h1 := sum_row (U := svdU G) (V := svdV G) (U' := svdU G') (V' := svdV G') fun _ => (1 : ℝ)
    have h2 := sum_col (U := svdU G) (V := svdV G) (U' := svdU G') (V' := svdV G') fun _ => (1 : ℝ)
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1 h2
    have h3 : (svdK G' : ℝ) ≤ svdK G := by exact_mod_cast hr
    rw [← hd] at h1
    rw [← hd'] at h2
    linarith
  have h1 : frob (G - G') (G - G') = ∑ i, ∑ j, ((a i - b j) * (a i - b j) * wpos (svdU G) (svdV G) (svdU G') (svdV G') i j +
      (a i + b j) * (a i + b j) * wneg (svdU G) (svdV G) (svdU G') (svdV G') i j) + ∑ i, a i * a i * d i + ∑ j, b j * b j * d' j := by
    rw [← hc.frob_sub a a b b, svd_eq, svd_eq]
  have h2 : frob (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) G') (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) G') =
      ∑ i, ∑ j, ((a i ^ e - b j ^ e) * (a i ^ e - b j ^ e) * wpos (svdU G) (svdV G) (svdU G') (svdV G') i j +
      (a i ^ e + b j ^ e) * (a i ^ e + b j ^ e) * wneg (svdU G) (svdV G) (svdU G') (svdV G') i j) + ∑ i, a i ^ e * a i ^ e * d i
        + ∑ j, b j ^ e * b j ^ e * d' j :=
    hc.frob_sub (fun i => a i ^ e) (fun i => a i ^ e) (fun j => b j ^ e) (fun j => b j ^ e)
  have h3 : frob (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) G') (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) G') ≤
      (2 * κ) ^ 2 * frob (G - G') (G - G') := by
    rw [h1, h2, mul_add, mul_add, Finset.mul_sum]
    have e1 : ∑ i, ∑ j, ((a i ^ e - b j ^ e) * (a i ^ e - b j ^ e) * wpos (svdU G) (svdV G) (svdU G') (svdV G') i j +
        (a i ^ e + b j ^ e) * (a i ^ e + b j ^ e) * wneg (svdU G) (svdV G) (svdU G') (svdV G') i j) ≤
        ∑ i, (2 * κ) ^ 2 * ∑ j, ((a i - b j) * (a i - b j) * wpos (svdU G) (svdV G) (svdU G') (svdV G') i j +
          (a i + b j) * (a i + b j) * wneg (svdU G) (svdV G) (svdU G') (svdV G') i j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have q1 : (a i ^ e - b j ^ e) * (a i ^ e - b j ^ e) ≤ (2 * κ) ^ 2 * ((a i - b j) * (a i - b j)) := by
        have q := rpow_diff_le he he1 hσ (ha1 i) (hb0 j)
        have q' := mul_self_le_mul_self (abs_nonneg _) q
        rw [abs_mul_abs_self] at q'
        have q'' : κ * |a i - b j| * (κ * |a i - b j|) = κ ^ 2 * ((a i - b j) * (a i - b j)) := by
          rw [← abs_mul_abs_self (a i - b j)]; ring
        rw [q''] at q'
        nlinarith [mul_nonneg (sq_nonneg κ) (mul_self_nonneg (a i - b j))]
      have q2 : (a i ^ e + b j ^ e) * (a i ^ e + b j ^ e) ≤ (2 * κ) ^ 2 * ((a i + b j) * (a i + b j)) := by
        have r1 := rpow_le_lin he1 hσ (ha1 i)
        have r2 : b j ^ e ≤ κ * (a i + b j) := by
          rcases le_total σ (b j) with hs | hs
          · exact (rpow_le_lin he1 hσ hs).trans (mul_le_mul_of_nonneg_left (by linarith [ha1 i]) hκ0.le)
          · calc b j ^ e ≤ σ ^ e := Real.rpow_le_rpow (hb0 j) hs he.le
              _ = κ * σ := hκσ.symm
              _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [ha1 i, hb0 j]) hκ0.le
        have r3 : a i ^ e + b j ^ e ≤ 2 * κ * (a i + b j) := by
          have := mul_nonneg hκ0.le (hb0 j)
          nlinarith
        have r4 : 0 ≤ a i ^ e + b j ^ e := add_nonneg (Real.rpow_nonneg (hσ.le.trans (ha1 i)) _) (Real.rpow_nonneg (hb0 j) _)
        calc _ ≤ (2 * κ * (a i + b j)) * (2 * κ * (a i + b j)) := mul_self_le_mul_self r4 r3
          _ = _ := by ring
      calc _ ≤ (2 * κ) ^ 2 * ((a i - b j) * (a i - b j)) * wpos (svdU G) (svdV G) (svdU G') (svdV G') i j +
            (2 * κ) ^ 2 * ((a i + b j) * (a i + b j)) * wneg (svdU G) (svdV G) (svdU G') (svdV G') i j :=
            add_le_add (mul_le_mul_of_nonneg_right q1 (wpos_nonneg i j)) (mul_le_mul_of_nonneg_right q2 (wneg_nonneg i j))
        _ = _ := by ring
    have s1 : ∀ x : ℝ, σ ≤ x → x ^ e * x ^ e ≤ κ ^ 2 * (x * x) := fun x hx => by
      have q := mul_self_le_mul_self (Real.rpow_nonneg (hσ.le.trans hx) _) (rpow_le_lin he1 hσ hx)
      calc _ ≤ _ := q
        _ = _ := by rw [hκ]; ring
    have e2 : ∑ i, a i ^ e * a i ^ e * d i ≤ κ ^ 2 * ∑ i, a i * a i * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc _ ≤ κ ^ 2 * (a i * a i) * d i := mul_le_mul_of_nonneg_right (s1 _ (ha1 i)) (hd0 i)
        _ = _ := by ring
    have e3 : ∑ j, b j ^ e * b j ^ e * d' j ≤ κ ^ 2 * ∑ j, b j * b j * d' j + κ ^ 2 * ∑ i, a i * a i * d i := by
      have t1 : ∑ j, b j ^ e * b j ^ e * d' j ≤ κ ^ 2 * ∑ j, b j * b j * d' j + (κ * σ) ^ 2 * ∑ j, d' j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rcases le_total σ (b j) with hs | hs
        · have := mul_le_mul_of_nonneg_right (s1 _ hs) (hd'0 j)
          have q := mul_nonneg (sq_nonneg (κ * σ)) (hd'0 j)
          linarith
        · have q := mul_self_le_mul_self (Real.rpow_nonneg (hb0 j) e) (Real.rpow_le_rpow (hb0 j) hs he.le)
          rw [← hκσ] at q
          have q1 := mul_le_mul_of_nonneg_right q (hd'0 j)
          have q2 := mul_nonneg (mul_nonneg (sq_nonneg κ) (mul_self_nonneg (b j))) (hd'0 j)
          nlinarith
      have t2 : (κ * σ) ^ 2 * ∑ i, d i ≤ κ ^ 2 * ∑ i, a i * a i * d i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have q := mul_self_le_mul_self hσ.le (ha1 i)
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (hd0 i)) (sq_nonneg κ)
        nlinarith
      have t3 := mul_le_mul_of_nonneg_left hdd (sq_nonneg (κ * σ))
      linarith
    have p1 : 0 ≤ κ ^ 2 * ∑ i, a i * a i * d i :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (mul_self_nonneg _) (hd0 i))
    have p2 : 0 ≤ κ ^ 2 * ∑ j, b j * b j * d' j :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (mul_self_nonneg _) (hd'0 i))
    nlinarith
  rw [← nF_sq, ← nF_sq] at h3
  have h4 : nF (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) G') ^ 2 ≤ (2 * κ * nF (G - G')) ^ 2 := by
    rw [mul_pow]; exact h3
  exact le_of_sq_le_sq h4 (by have := nF_nonneg (G - G'); positivity)

theorem rpow_lip {e : ℝ} (he : 1 ≤ e) {R : ℝ} (hR : 0 ≤ R) {a b : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) :
    |a ^ e - b ^ e| ≤ e * R ^ (e - 1) * |a - b| := by
  have h := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ => x ^ e)
    (f' := fun x => e * x ^ (e - 1)) (C := e * R ^ (e - 1))
    (fun x hx => (Real.hasDerivAt_rpow_const (Or.inr he)).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (by linarith)) (by linarith)) hb ha
  exact h

theorem rpow_lip_above {e : ℝ} (he : 0 < e) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, c ≤ a → a ≤ R → 0 ≤ b → b ≤ R → |a ^ e - b ^ e| ≤ C * |a - b| := by
  rcases le_total e 1 with h1 | h1
  · exact ⟨c ^ (e - 1), Real.rpow_nonneg hc.le _, fun a b ha _ hb _ => rpow_diff_le he h1 hc ha hb⟩
  · refine ⟨e * |R| ^ (e - 1), mul_nonneg he.le (Real.rpow_nonneg (abs_nonneg _) _), fun a b ha haR hb hbR => ?_⟩
    exact rpow_lip h1 (abs_nonneg R) ⟨hc.le.trans ha, haR.trans (le_abs_self R)⟩ ⟨hb, hbR.trans (le_abs_self R)⟩

theorem sval_le_nF (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : sval A i ≤ nF A := by
  rw [nF_eq]; exact sval_le_schatten two_ne_zero A i

theorem nF_le_dnorm {p : ℝ≥0∞} (hp : 1 < p) (A : Matrix (Fin m) (Fin n) ℝ) : nF A ≤ (n + 1) * dnorm p A := by
  have h0 := dnorm_nonneg p A
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [nF_sq, ← sum_sval_sq]
  calc ∑ i : Fin n, sval A i ^ 2 ≤ ∑ _i : Fin n, dnorm p A ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sval_nonneg _ _) (sval_le_dnorm hp A i) 2
    _ = n * dnorm p A ^ 2 := by simp
    _ ≤ _ := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

theorem power_sens_gen {e β : ℝ} (he : 0 < e) (hβ : 0 < β) (hβe : 1 - e ≤ β) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G G' : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ), 0 < σ → σ ≤ R → nF G ≤ R → nF G' ≤ R →
      svdK G' ≤ svdK G → (∀ i, i < svdK G → σ ≤ sval G i) →
      nF (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) G') ≤ C * σ ^ (-β) * nF (G - G') := by
  rcases le_total e 1 with h1 | h1
  · refine ⟨2 * R ^ (β + e - 1), by positivity, fun G G' σ hσ hσR _ _ hr hG => ?_⟩
    refine (power_sens he h1 hσ hr hG).trans (mul_le_mul_of_nonneg_right ?_ (nF_nonneg _))
    have h2 : σ ^ (e - 1) = σ ^ (β + e - 1) * σ ^ (-β) := by rw [← Real.rpow_add hσ]; congr 1; ring
    have h3 : σ ^ (β + e - 1) ≤ R ^ (β + e - 1) := Real.rpow_le_rpow hσ.le hσR (by linarith)
    rw [h2]
    have := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hσ.le (-β))
    linarith
  · refine ⟨e * R ^ (e - 1) * R ^ β, by positivity, fun G G' σ hσ hσR hGR hG'R _ _ => ?_⟩
    have h2 : ∀ A : Matrix (Fin m) (Fin n) ℝ, nF A ≤ R →
        sfun (fun x => x ^ e) A = sfun (fun x => (min (max x 0) R) ^ e) A := fun A hA => by
      unfold sfun
      congr 1
      funext i
      change sval A i ^ e = min (max (sval A i) 0) R ^ e
      rw [max_eq_left (sval_nonneg _ _), min_eq_left ((sval_le_nF A i).trans hA)]
    rw [h2 G hGR, h2 G' hG'R]
    have h3 := sfun_lipschitz (f := fun x : ℝ => (min (max x 0) R) ^ e) (by simp [hR.le, he.ne'])
      (C := e * R ^ (e - 1)) (by positivity) (fun a b ha hb => by
        refine (rpow_lip h1 hR.le ⟨le_min (le_max_right _ _) hR.le, min_le_right _ _⟩
          ⟨le_min (le_max_right _ _) hR.le, min_le_right _ _⟩).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [max_eq_left ha, max_eq_left hb]
        exact (abs_min_sub_min_le_max a R b R).trans (by simp)) G G'
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (nF_nonneg _))
    have h4 : 1 ≤ R ^ β * σ ^ (-β) := by
      rw [Real.rpow_neg hσ.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hσ _)]
      exact Real.rpow_le_rpow hσ.le hσR hβ.le
    have h5 : 0 ≤ e * R ^ (e - 1) := by positivity
    nlinarith

/-- The Lipschitz property of `Φ_p` used after (4.1) in Section 4, with an explicit dependence on the
smallest singular value. -/
theorem sdir_sens {p : ℝ≥0} (hp : 1 < p) {β : ℝ} (hβ : 0 < β) (hβe : 1 - 1 / ((p : ℝ) - 1) ≤ β) {c : ℝ} (hc : 0 < c)
    (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (G G' X' : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ), 0 < σ → c ≤ nF G → nF G ≤ R →
      svdK G' ≤ svdK G → (∀ i, i < svdK G → σ ≤ sval G i) → schatten p X' ≤ 1 → (G' ≠ 0 → X' = sdir p G') →
      nF (sdir p G - X') ≤ K * σ ^ (-β) * nF (G - G') := by
  rcases lt_or_ge R c with hRc | hcR
  · exact ⟨0, le_rfl, fun G G' X' σ _ h1 h2 => absurd (h1.trans h2) (not_le.2 hRc)⟩
  have hR : 0 < R := hc.trans_le hcR
  have hp1 : (1 : ℝ≥0∞) < p := by exact_mod_cast hp
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  set e : ℝ := 1 / ((p : ℝ) - 1) with he
  have he0 : 0 < e := one_div_pos.2 (by linarith)
  set B : ℝ := √(m * n * n) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  obtain ⟨C1, hC1, h1⟩ := power_sens_gen (m := m) (n := n) he0 hβ hβe (R := 2 * R) (by positivity)
  set c1 : ℝ := c / (n + 1) with hc1
  have hc1p : 0 < c1 := by positivity
  obtain ⟨C2, hC2, h2⟩ := rpow_lip_above he0 hc1p (B * (2 * R))
  refine ⟨c1 ^ (-e) * C1 + c1 ^ (-e) * (C2 * B) * B * R ^ β + 4 * B / c * R ^ β, by positivity,
    fun G G' X' σ hσ hcG hGR hr hG hX' hXs => ?_⟩
  have hG0 : G ≠ 0 := by rintro rfl; rw [nF_zero] at hcG; linarith
  have hk : 0 < svdK G := svdK_pos_of_ne hG0
  have hσR : σ ≤ R := (hG 0 hk).trans ((sval_le_nF _ _).trans hGR)
  have hσβ : 1 ≤ R ^ β * σ ^ (-β) := by
    rw [Real.rpow_neg hσ.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hσ _)]
    exact Real.rpow_le_rpow hσ.le hσR hβ.le
  have hS0 : 0 < σ ^ (-β) := Real.rpow_pos_of_pos hσ _
  have hball : ∀ X : Matrix (Fin m) (Fin n) ℝ, schatten p X ≤ 1 → nF X ≤ B := fun X hX =>
    (nF_le_schatten hp0 X).trans ((mul_le_mul_of_nonneg_left hX hB0).trans (mul_one B).le)
  have hsG := hball _ (sdir_spec hp1 G).1
  have hD := nF_nonneg (G - G')
  have pos1 : 0 ≤ c1 ^ (-e) * C1 * σ ^ (-β) * nF (G - G') := by positivity
  have pos2 : 0 ≤ c1 ^ (-e) * (C2 * B) * B * nF (G - G') := by positivity
  have pos3 : 0 ≤ 4 * B / c * nF (G - G') := by positivity
  have up : ∀ x, 0 ≤ x → x ≤ x * (R ^ β * σ ^ (-β)) := fun x hx => le_mul_of_one_le_right hx hσβ
  rcases le_or_gt (c / 2) (nF (G - G')) with hfar | hnear
  · have h3 : nF (sdir p G - X') ≤ 4 * B / c * nF (G - G') := by
      calc nF (sdir p G - X') ≤ B + B := (nF_sub _ _).trans (add_le_add hsG (hball _ hX'))
        _ = 4 * B / c * (c / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfar (by positivity)
    have h4 := up _ pos3
    have h5 := up _ pos2
    calc _ ≤ _ := h3
      _ ≤ _ := h4
      _ ≤ _ := by linarith [mul_nonneg pos2 (zero_le_one.trans hσβ)]
  have hG'c : c / 2 < nF G' := by
    have := nF_add (G - G') G'
    rw [sub_add_cancel] at this
    linarith
  have hG'R : nF G' ≤ 2 * R := by
    have := nF_sub G (G - G')
    rw [sub_sub_cancel] at this
    linarith
  have hG'0 : G' ≠ 0 := by rintro rfl; rw [nF_zero] at hG'c; linarith
  rw [hXs hG'0]
  set D := dnorm p G with hDd
  set D' := dnorm p G' with hD'd
  have hDc : c1 ≤ D := by
    rw [hc1, div_le_iff₀ (by positivity), mul_comm]
    exact hcG.trans (nF_le_dnorm hp1 G)
  have hD0 : 0 < D := hc1p.trans_le hDc
  have hD'0 : 0 < D' := dnorm_pos hp1 hG'0
  have hDR : D ≤ B * (2 * R) := (dnorm_le_nF hp1 G).trans (mul_le_mul_of_nonneg_left (by linarith) hB0)
  have hD'R : D' ≤ B * (2 * R) := (dnorm_le_nF hp1 G').trans (mul_le_mul_of_nonneg_left hG'R hB0)
  have hDe : (0 : ℝ) < D ^ e := Real.rpow_pos_of_pos hD0 _
  have hD'e : (0 : ℝ) < D' ^ e := Real.rpow_pos_of_pos hD'0 _
  have hinv : (D ^ e)⁻¹ ≤ c1 ^ (-e) := by
    rw [Real.rpow_neg hc1p.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc1p _) (Real.rpow_le_rpow hc1p.le hDc he0.le)
  have hsplit : sdir p G - sdir p G' = (D ^ e)⁻¹ • (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) G') +
      ((D ^ e)⁻¹ * (D' ^ e - D ^ e)) • sdir p G' := by
    have q1 : sfun (fun x => x ^ e) G' = D' ^ e • sdir p G' := by
      rw [sdir_eq hp G', smul_smul, mul_inv_cancel₀ hD'e.ne', one_smul]
    have q2 : sdir p G = (D ^ e)⁻¹ • sfun (fun x => x ^ e) G := sdir_eq hp G
    rw [q2, q1, smul_sub, smul_smul, mul_sub, inv_mul_cancel₀ hDe.ne', sub_smul, one_smul]
    abel
  have t1 := h1 G G' σ hσ (by linarith) (by linarith) hG'R hr hG
  have t2 := h2 D D' hDc hDR hD'0.le hD'R
  have t3 := abs_dnorm_sub_le hp1 G G'
  have t4 := hball _ (sdir_spec hp1 G').1
  have a1 : nF ((D ^ e)⁻¹ • (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) G')) ≤
      c1 ^ (-e) * C1 * σ ^ (-β) * nF (G - G') := by
    rw [nF_smul, abs_of_pos (inv_pos.2 hDe)]
    calc _ ≤ c1 ^ (-e) * (C1 * σ ^ (-β) * nF (G - G')) :=
          mul_le_mul hinv t1 (nF_nonneg _) (by positivity)
      _ = _ := by ring
  have a2 : nF (((D ^ e)⁻¹ * (D' ^ e - D ^ e)) • sdir p G') ≤ c1 ^ (-e) * (C2 * B) * B * nF (G - G') := by
    rw [nF_smul, abs_mul, abs_of_pos (inv_pos.2 hDe), abs_sub_comm]
    have b1 : |D ^ e - D' ^ e| ≤ C2 * (B * nF (G - G')) := t2.trans (mul_le_mul_of_nonneg_left t3 hC2)
    calc _ ≤ c1 ^ (-e) * (C2 * (B * nF (G - G'))) * B :=
          mul_le_mul (mul_le_mul hinv b1 (abs_nonneg _) (by positivity)) t4 (nF_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hsplit]
  refine (nF_add _ _).trans ((add_le_add a1 (a2.trans (up _ pos2))).trans ?_)
  have := mul_nonneg pos3 (zero_le_one.trans hσβ)
  linarith

end SchattenPDeepLinearCriticalExponents
