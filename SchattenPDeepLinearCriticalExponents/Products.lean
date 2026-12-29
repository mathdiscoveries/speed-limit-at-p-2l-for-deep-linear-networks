/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Horn
public import SchattenPDeepLinearCriticalExponents.Chain
public import SchattenPDeepLinearCriticalExponents.Weyl
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Products in Schatten classes

Let two sequences be nonnegative and the first one descending. If the partial products of the first
are at most those of the second, then so are the sums of powers. With Horn's inequality and Hölder's
inequality this bounds, for `0 < p ≤ ∞` and `L ≥ 1`, the Schatten quasi-norm with exponent `p/L` of
a product of `L` matrices by the product of their Schatten-`p` norms.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SchattenPDeepLinearCriticalExponents

/-- Lemma 0 of the written proof, in the form in which it is used. -/
theorem sum_rpow_le_of_prod_le {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxa : Antitone x)
    (n : ℕ) (hxy : ∀ k ≤ n, ∏ i ∈ Finset.range k, x i ≤ ∏ i ∈ Finset.range k, y i) {c : ℝ} (hc : 0 < c) :
    ∑ i ∈ Finset.range n, x i ^ c ≤ ∑ i ∈ Finset.range n, y i ^ c ∧
      (∑ i ∈ Finset.range n, x i ^ c = ∑ i ∈ Finset.range n, y i ^ c → ∀ i < n, x i = y i) := by
  -- the positive terms of `x` are the first `m` ones
  obtain ⟨m, hmn, hpos, hzero⟩ : ∃ m ≤ n, (∀ i < m, 0 < x i) ∧ ∀ i, m ≤ i → i < n → x i = 0 := by
    induction n with
    | zero => exact ⟨0, le_rfl, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨m, h1, h2, h3⟩ := ih fun k hk => hxy k (hk.trans (Nat.le_succ n))
      by_cases hn : 0 < x n
      · exact ⟨n + 1, le_rfl, fun i hi => hn.trans_le (hxa (Nat.lt_succ_iff.1 hi)), fun i h h' => by omega⟩
      · refine ⟨m, h1.trans (Nat.le_succ n), h2, fun i hi hi' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · exact h3 i hi h
        · rw [h]; exact le_antisymm (not_lt.1 hn) (hx n)
  have hypos : ∀ i < m, 0 < y i := by
    intro i hi
    have h1 : 0 < ∏ i ∈ Finset.range m, y i :=
      (Finset.prod_pos fun i hi => hpos i (Finset.mem_range.1 hi)).trans_le (hxy m hmn)
    refine lt_of_le_of_ne (hy i) fun h => ?_
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hi) h.symm] at h1
    exact lt_irrefl _ h1
  set d : ℕ → ℝ := fun i => Real.log (y i) - Real.log (x i) with hd
  have hD : ∀ k ≤ m, 0 ≤ ∑ i ∈ Finset.range k, d i := by
    intro k hk
    have hxk : ∀ i ∈ Finset.range k, x i ≠ 0 := fun i hi =>
      (hpos i ((Finset.mem_range.1 hi).trans_le hk)).ne'
    have hyk : ∀ i ∈ Finset.range k, y i ≠ 0 := fun i hi =>
      (hypos i ((Finset.mem_range.1 hi).trans_le hk)).ne'
    rw [hd, Finset.sum_sub_distrib, ← Real.log_prod hyk, ← Real.log_prod hxk, sub_nonneg]
    exact Real.log_le_log (Finset.prod_pos fun i hi => lt_of_le_of_ne (hx i) (hxk i hi).symm)
      (hxy k (hk.trans hmn))
  have hAbel : ∀ k ≤ m, x k ^ c * ∑ i ∈ Finset.range k, d i ≤ ∑ i ∈ Finset.range k, x i ^ c * d i := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : x (k + 1) ^ c ≤ x k ^ c := Real.rpow_le_rpow (hx _) (hxa (Nat.le_succ k)) hc.le
      have h3 := mul_le_mul_of_nonneg_right h2 (hD (k + 1) hk)
      rw [Finset.sum_range_succ _ k] at h3 ⊢
      rw [Finset.sum_range_succ _ k]
      linarith [mul_add (x k ^ c) (∑ i ∈ Finset.range k, d i) (d k)]
  have hstep : ∀ i < m, x i ^ c + c * (x i ^ c * d i) ≤ y i ^ c ∧
      (y i ^ c = x i ^ c + c * (x i ^ c * d i) → x i = y i) := by
    intro i hi
    have hyx : y i ^ c = x i ^ c * Real.exp (c * d i) := by
      rw [Real.rpow_def_of_pos (hypos i hi), Real.rpow_def_of_pos (hpos i hi), ← Real.exp_add]
      congr 1; simp only [hd]; ring
    have hxc : 0 < x i ^ c := Real.rpow_pos_of_pos (hpos i hi) c
    constructor
    · rw [hyx]
      nlinarith [Real.add_one_le_exp (c * d i)]
    · intro h
      by_contra hne
      have hdne : c * d i ≠ 0 := by
        refine mul_ne_zero hc.ne' fun h0 => hne ?_
        exact (Real.log_injOn_pos (hypos i hi) (hpos i hi) (sub_eq_zero.1 h0)).symm
      have := Real.add_one_lt_exp hdne
      rw [hyx] at h
      nlinarith
  have hsplit : ∀ z : ℕ → ℝ, ∑ i ∈ Finset.range n, z i =
      ∑ i ∈ Finset.range m, z i + ∑ i ∈ Finset.Ico m n, z i := fun z =>
    (Finset.sum_range_add_sum_Ico z hmn).symm
  have hxt : ∑ i ∈ Finset.Ico m n, x i ^ c = 0 := Finset.sum_eq_zero fun i hi => by
    rw [hzero i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2, Real.zero_rpow hc.ne']
  have hyt : 0 ≤ ∑ i ∈ Finset.Ico m n, y i ^ c := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hy i) c
  have h1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range m) => (hstep i (Finset.mem_range.1 hi)).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 : 0 ≤ c * ∑ i ∈ Finset.range m, x i ^ c * d i :=
    mul_nonneg hc.le ((mul_nonneg (Real.rpow_nonneg (hx m) c) (hD m le_rfl)).trans (hAbel m le_rfl))
  constructor
  · rw [hsplit, hsplit (fun i => y i ^ c), hxt]
    linarith
  · intro h i hi
    rw [hsplit, hsplit (fun i => y i ^ c), hxt] at h
    by_cases him : i < m
    · refine (hstep i him).2 ?_
      have h3 : ∑ i ∈ Finset.range m, (y i ^ c - (x i ^ c + c * (x i ^ c * d i))) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
        sub_nonneg.2 (hstep i (Finset.mem_range.1 hi)).1).1 h3 i (Finset.mem_range.2 him)
      linarith
    · have h3 : ∑ i ∈ Finset.Ico m n, y i ^ c = 0 := by linarith
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Real.rpow_nonneg (hy i) c).1 h3 i
        (Finset.mem_Ico.2 ⟨not_lt.1 him, hi⟩)
      rw [hzero i (not_lt.1 him) hi, (Real.rpow_eq_zero (hy i) hc.ne').1 h4]

/-- The Hölder step in (0.1) of the written proof. -/
theorem sum_prod_rpow_le {ι : Type*} (s : Finset ι) {L : ℕ} (hL : 0 < L) (z : Fin L → ι → ℝ)
    (hz : ∀ l i, 0 ≤ z l i) :
    ∑ i ∈ s, ∏ l, z l i ^ (1 / (L : ℝ)) ≤ ∏ l, (∑ i ∈ s, z l i) ^ (1 / (L : ℝ)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set S : Fin L → ℝ := fun l => ∑ i ∈ s, z l i with hS
  have hS0 : ∀ l, 0 ≤ S l := fun l => Finset.sum_nonneg fun i _ => hz l i
  by_cases h0 : ∃ l, S l = 0
  · obtain ⟨l, hl⟩ := h0
    have h1 : ∀ i ∈ s, z l i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz l i).1 hl
    rw [Finset.sum_eq_zero fun i hi => Finset.prod_eq_zero (Finset.mem_univ l) (by
      rw [h1 i hi, Real.zero_rpow (by positivity)])]
    exact Finset.prod_nonneg fun l _ => Real.rpow_nonneg (hS0 l) _
  · push Not at h0
    have hSp : ∀ l, 0 < S l := fun l => lt_of_le_of_ne (hS0 l) (h0 l).symm
    have h1 : ∀ i ∈ s, ∏ l, (z l i / S l) ^ (1 / (L : ℝ)) ≤ ∑ l, 1 / (L : ℝ) * (z l i / S l) :=
      fun i _ => Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (L : ℝ))
        (fun l => z l i / S l) (fun _ _ => by positivity) (by simp [hL'.ne'])
        fun l _ => div_nonneg (hz l i) (hS0 l)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_comm] at h2
    have h3 : ∑ l : Fin L, ∑ i ∈ s, 1 / (L : ℝ) * (z l i / S l) = 1 := by
      have : ∀ l, ∑ i ∈ s, 1 / (L : ℝ) * (z l i / S l) = 1 / L := fun l => by
        rw [← Finset.mul_sum, ← Finset.sum_div]
        change 1 / (L : ℝ) * (S l / S l) = 1 / L
        rw [div_self (h0 l), mul_one]
      rw [Finset.sum_congr rfl fun l _ => this l]
      simp [hL'.ne']
    rw [h3] at h2
    have h4 : ∀ i, ∏ l, z l i ^ (1 / (L : ℝ)) =
        (∏ l, S l ^ (1 / (L : ℝ))) * ∏ l, (z l i / S l) ^ (1 / (L : ℝ)) := fun i => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← Real.mul_rpow (hS0 l) (div_nonneg (hz l i) (hS0 l)), mul_div_cancel₀ _ (h0 l)]
    simp only [h4, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun l _ => Real.rpow_nonneg (hS0 l) _) h2

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem sval_one_le (n i : ℕ) : sval (1 : Matrix (Fin n) (Fin n) ℝ) i ≤ 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) =
      dec (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ => 1) (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [dec]
  refine (sval_antitone _ (Nat.zero_le i)).trans ?_
  rw [h1, sval_zero_dec_le (by simp) (by simp) (fun _ => zero_le_one) zero_le_one]
  exact fun _ => le_rfl

/-- The Horn step in (0.1) of the written proof. -/
theorem horn_net (W : Layers h) (k : ℕ) :
    ∏ i ∈ Finset.range k, sval (net W) i ≤ ∏ i ∈ Finset.range k, ∏ l, sval (lay W l) i := by
  have key : ∀ j : Fin (L + 1), ∏ i ∈ Finset.range k, sval (pre W j) i ≤
      ∏ i ∈ Finset.range k, ∏ l : Fin L, if l.castSucc < j then sval (lay W l) i else 1 := by
    intro j
    induction j using Fin.induction with
    | zero =>
      rw [pre_zero]
      refine (Finset.prod_le_one₀ (fun i _ => sval_nonneg _ i) fun i _ => sval_one_le _ i).trans ?_
      simp
    | succ j ih =>
      rw [pre_succ]
      refine (horn _ _ k).trans ?_
      rw [Finset.prod_mul_distrib]
      refine (mul_le_mul_of_nonneg_left ih (Finset.prod_nonneg fun i _ => sval_nonneg _ i)).trans
        (le_of_eq ?_)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ) (fun l : Fin L => if l.castSucc < j.succ then _ else _)
          (Finset.mem_univ j)]
      rw [ite_eq_right (lt_irrefl _), ite_eq_left j.castSucc_lt_succ, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl
      have : l.castSucc < j.succ ↔ l.castSucc < j.castSucc := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have := Fin.val_ne_of_ne hlj
        omega
      simp only [this]
  have h1 := key (Fin.last L)
  rw [net_eq_pre]
  simpa [Fin.castSucc_lt_last] using h1

theorem toReal_div_nat (p : ℝ≥0∞) (L : ℕ) : (p / (L : ℝ≥0∞)).toReal = p.toReal / L := by
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- The inequality (0.1) of the written proof. -/
theorem schatten_net_le (hL : 0 < L) {p : ℝ≥0∞} (hp : p ≠ 0) (W : Layers h) :
    schatten (p / (L : ℝ≥0∞)) (net W) ≤ ∏ l, schatten p (lay W l) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  by_cases hp' : p = ∞
  · subst hp'
    rw [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top L), schatten_top]
    simp only [schatten_top]
    simpa using horn_net W 1
  · have hP := ENNReal.toReal_pos hp hp'
    set P := p.toReal with hPd
    have hr0 : p / (L : ℝ≥0∞) ≠ 0 := by simp [hp, ENNReal.div_eq_zero_iff]
    have hr' : p / (L : ℝ≥0∞) ≠ ∞ := by
      simp [ENNReal.div_eq_top, hp', hp, hL.ne']
    have hr : 0 < P / L := by positivity
    refine (Real.rpow_le_rpow_iff (schatten_nonneg _ _)
      (Finset.prod_nonneg fun l _ => schatten_nonneg _ _) hr).1 ?_
    have e1 := schatten_rpow hr0 hr' (net W)
    rw [toReal_div_nat] at e1
    rw [e1]
    set N := h 0 + ∑ l : Fin L, h l.castSucc with hN
    have hN0 : h 0 ≤ N := Nat.le_add_right _ _
    have hNl : ∀ l : Fin L, h l.castSucc ≤ N := fun l =>
      (Finset.single_le_sum (f := fun l : Fin L => h l.castSucc) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
    have ext : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℝ), 0 < r → n ≤ N →
        ∑ i : Fin n, sval A i ^ r = ∑ i ∈ Finset.range N, sval A i ^ r := by
      intro m n A r hr hn
      rw [Fin.sum_univ_eq_sum_range (fun i => sval A i ^ r) n]
      refine Finset.sum_subset (Finset.range_mono hn) fun i _ hi => ?_
      rw [sval_of_le A (not_lt.1 fun h => hi (Finset.mem_range.2 h)), Real.zero_rpow hr.ne']
    rw [ext _ _ hr hN0]
    refine (sum_rpow_le_of_prod_le (sval_nonneg _) (y := fun i => ∏ l, sval (lay W l) i)
      (fun i => Finset.prod_nonneg fun l _ => sval_nonneg _ _) (sval_antitone _) N
      (fun k _ => horn_net W k) hr).1.trans ?_
    have e2 : ∀ i, (∏ l, sval (lay W l) i) ^ (P / L) = ∏ l, (sval (lay W l) i ^ P) ^ (1 / (L : ℝ)) := by
      intro i
      rw [← Real.finsetProd_rpow _ _ fun l _ => sval_nonneg _ _]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← Real.rpow_mul (sval_nonneg _ _)]
      congr 1; ring
    simp only [e2]
    refine (sum_prod_rpow_le _ hL (fun l i => sval (lay W l) i ^ P)
      fun l i => Real.rpow_nonneg (sval_nonneg _ _) _).trans (le_of_eq ?_)
    rw [← Real.finsetProd_rpow _ _ fun l _ => schatten_nonneg _ _]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← ext (lay W l) P hP (hNl l), ← schatten_rpow hp hp', ← Real.rpow_mul (schatten_nonneg _ _)]
    congr 1; ring

end SchattenPDeepLinearCriticalExponents
