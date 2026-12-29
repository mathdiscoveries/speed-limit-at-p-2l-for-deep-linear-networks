/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.DiagPath
public import SchattenPDeepLinearCriticalExponents.Gronwall

/-!
# The scalar equations of aligned balanced solutions

The computational part of Lemma 8 of the written proof, for `L ≥ 2`, `1 < p < ∞` and a balanced
solution of the flow that is diagonal in a frame of matching singular vectors with values `s_i`. At
almost every time at which the gradient does not vanish, the entries solve the scalar system (7.2).
The defects `(s_i - u_i ^ L)²` never increase. If all `s_i > 0` and `0 < u_i(0)`, `u_i(0) ^ L <
s_i`, then the entries stay positive, do not decrease, and satisfy `u_i ^ L ≤ s_i`.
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

/-- The entry `(s_i - u_i ^ L) u_i ^ (L - 1)` of the gradient at aligned balanced weights. -/
def gam (L : ℕ) (s u : Fin r → ℝ) (i : Fin r) : ℝ := (s i - u i ^ L) * u i ^ (L - 1)

/-- The normalisation `(∑ |γ_j| ^ (p/(p-1))) ^ (1/p)` of the steepest direction. -/
def nrm (p : ℝ) (γ : Fin r → ℝ) : ℝ := (∑ j, |γ j| ^ (p / (p - 1))) ^ (1 / p)

/-- The signed power `sg x * |x| ^ (1/(p-1))`, where `sg x` is `1` for `x ≥ 0` and `-1` for `x < 0`. -/
def ph (p x : ℝ) : ℝ := sg x * |x| ^ (1 / (p - 1))

theorem ph_of_nonneg {p x : ℝ} (hx : 0 ≤ x) : ph p x = x ^ (1 / (p - 1)) := by
  rw [ph, sg, ite_eq_left hx, one_mul, abs_of_nonneg hx]

theorem mul_ph_nonneg (p x : ℝ) : 0 ≤ x * ph p x := by
  have h1 : x * ph p x = |x| * |x| ^ (1 / (p - 1)) := by
    calc x * ph p x = (sg x * x) * |x| ^ (1 / (p - 1)) := by rw [ph]; ring
      _ = _ := by
        congr 1
        nth_rewrite 2 [← sg_mul_abs x]
        rw [← mul_assoc, sg_mul_self, one_mul]
  rw [h1]; positivity

theorem nrm_pos {p : ℝ} {γ : Fin r → ℝ} (hγ : γ ≠ 0) : 0 < nrm p γ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hγ
  exact Real.rpow_pos_of_pos (Finset.sum_pos' (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (abs_pos.2 hi) _⟩) _

theorem sdir_dec_signed {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (a : Fin r → ℝ) :
    sdir p (dec U a V) = dec U (fun i => (nrm p a)⁻¹ * ph p (a i)) V := by
  obtain ⟨h1, h2⟩ := dec_signed hU a V
  rw [h2, sdir_dec hp h1 hV fun i => abs_nonneg _, dec_smul]
  congr 1
  rw [dec, dec, Matrix.mul_assoc U (Matrix.diagonal fun i => sg (a i)), Matrix.diagonal_mul_diagonal]
  rfl

/-- The scalar system (7.2) of the written proof. -/
theorem aligned_ode (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q)
    {u : ℝ → Fin r → ℝ} (hF : Flow p M fun t => diagLayers Q fun _ => u t) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∃ u' : Fin r → ℝ, (∀ i, HasDerivAt (fun τ => u τ i) (u' i) t) ∧
      (∑ i, |u' i| ^ (p : ℝ)) ^ (1 / (p : ℝ)) ≤ 1 ∧ (∀ i, 0 ≤ gam L s (u t) i * u' i) ∧
      (gam L s (u t) ≠ 0 → ∀ i, u' i = (nrm p (gam L s (u t)))⁻¹ * ph p (gam L s (u t) i)) := by
  have hL0 : 0 < L := by omega
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  set l₀ : Fin L := ⟨0, hL0⟩
  filter_upwards [hF.1.ae_hasDerivAt, hF.2] with t h1 h2
  set u' : Fin r → ℝ := fun i => ∑ x, ∑ y, Q l₀.succ x i *
    velocity (fun t => diagLayers Q fun _ => u t) t l₀ x y * Q l₀.castSucc y i with hu'
  have hder : ∀ i, HasDerivAt (fun τ => u τ i) (u' i) t := by
    intro i
    have h3 : HasDerivAt (fun τ => ∑ x, ∑ y, Q l₀.succ x i * diagLayers Q (fun _ => u τ) l₀ x y * Q l₀.castSucc y i)
        (u' i) t := HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ((h1 l₀ x y).const_mul _).mul_const _
    have h4 : (fun τ => ∑ x, ∑ y, Q l₀.succ x i * diagLayers Q (fun _ => u τ) l₀ x y * Q l₀.castSucc y i) =
        fun τ => u τ i := by
      ext τ; exact diag_entry (hQ.1 _) (hQ.1 _) (u τ) i
    rwa [h4] at h3
  have hvel := velocity_diagLayers Q (v := fun τ _ => u τ) (v' := fun _ => u') (t := t) fun _ i => hder i
  rw [hvel] at h2
  have hG : ∀ l, grad (M - net (diagLayers Q fun _ => u t)) (diagLayers Q fun _ => u t) l =
      dec (Q l.succ) (gam L s (u t)) (Q l.castSucc) := by
    intro l
    have h3 := grad_res_diag hL hQ 1 (fun _ => u t) l
    rw [res, one_smul] at h3
    rw [h3]
    congr 1
    ext i
    rw [Finset.prod_const, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
      Fintype.card_fin, one_mul, gam]
  have h3 := (isSteepest_iff_dnorm hp1 _ _ l₀ _).1 (h2 l₀)
  rw [hG] at h3
  change schatten p (dec (Q l₀.succ) u' (Q l₀.castSucc)) ≤ 1 ∧
    dnorm p _ ≤ frob _ (dec (Q l₀.succ) u' (Q l₀.castSucc)) at h3
  have hsp := h3.1
  rw [schatten_dec_abs hp0 ENNReal.coe_ne_top (hQ.1 _) (hQ.1 _)] at hsp
  have hform : gam L s (u t) ≠ 0 → ∀ i, u' i = (nrm p (gam L s (u t)))⁻¹ * ph p (gam L s (u t) i) := by
    intro hγ i
    have hG0 : dec (Q l₀.succ) (gam L s (u t)) (Q l₀.castSucc) ≠ 0 := by
      intro h0
      apply hγ
      ext i
      rw [← diag_entry (hQ.1 l₀.succ) (hQ.1 l₀.castSucc) (gam L s (u t)) i, h0]; simp
    have h4 := eq_sdir hp1 ENNReal.coe_ne_top hG0 h3.1 h3.2
    rw [sdir_dec_signed hp (hQ.1 _) (hQ.1 _)] at h4
    rw [← diag_entry (hQ.1 l₀.succ) (hQ.1 l₀.castSucc) u' i, h4, diag_entry (hQ.1 l₀.succ) (hQ.1 l₀.castSucc)]
  refine ⟨u', hder, hsp, fun i => ?_, hform⟩
  by_cases hγ : gam L s (u t) = 0
  · rw [hγ]; simp
  · rw [hform hγ i, mul_left_comm]
    exact mul_nonneg (inv_nonneg.2 (nrm_pos hγ).le) (mul_ph_nonneg _ _)

theorem aligned_isAC (hL : 0 < L) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : ∀ j, (Q j)ᵀ * Q j = 1)
    {u : ℝ → Fin r → ℝ} (hF : IsPath fun t => diagLayers Q fun _ => u t) (i : Fin r) : IsAC fun t => u t i := by
  set l₀ : Fin L := ⟨0, hL⟩
  have h4 : (fun τ => ∑ x, ∑ y, Q l₀.succ x i * diagLayers Q (fun _ => u τ) l₀ x y * Q l₀.castSucc y i) =
      fun τ => u τ i := by
    ext τ; exact diag_entry (hQ _) (hQ _) (u τ) i
  rw [← h4]
  exact IsAC.sum _ fun x _ => IsAC.sum _ fun y _ => ((IsAC.const _).mul (hF.entry l₀ x y)).mul (IsAC.const _)

theorem IsAC.pow {f : ℝ → ℝ} (hf : IsAC f) (n : ℕ) : IsAC fun t => f t ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact IsAC.const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

/-- The invariants of Lemma 8. -/
theorem aligned_defect (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q)
    {u : ℝ → Fin r → ℝ} (hF : Flow p M fun t => diagLayers Q fun _ => u t) (i : Fin r) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : (s i - u b i ^ L) ^ 2 ≤ (s i - u a i ^ L) ^ 2 := by
  have hAC := aligned_isAC (by omega : 0 < L) hQ.1 hF.1 i
  have h1 : IsAC fun t => (s i - u t i ^ L) ^ 2 := by
    have h2 := ((IsAC.const (s i)).add (hAC.pow L).neg).pow 2
    simpa only [← sub_eq_add_neg] using h2
  refine ac_anti hab (h1.on ha hab) ?_
  filter_upwards [ae_Ioo_of_ae (aligned_ode hL hp hQ hF) ha (b := b)] with t ht htab
  obtain ⟨u', h2, -, h3, -⟩ := ht htab
  refine ⟨_, (((h2 i).pow L).const_sub (s i)).pow 2, ?_⟩
  have h4 := h3 i
  rw [gam] at h4
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have : ((2 : ℕ) : ℝ) * (s i - u t i ^ L) ^ (2 - 1) * -(↑L * u t i ^ (L - 1) * u' i) =
      -(2 * L) * ((s i - u t i ^ L) * u t i ^ (L - 1) * u' i) := by push_cast; ring
  exact this.trans_le (mul_nonpos_of_nonpos_of_nonneg (by linarith) h4)

theorem aligned_bounds (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} (hs : ∀ i, 0 < s i) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ}
    (hQ : IsSingularFrame M s Q) {u : ℝ → Fin r → ℝ} (hF : Flow p M fun t => diagLayers Q fun _ => u t)
    (h0 : ∀ i, 0 < u 0 i ∧ u 0 i ^ L < s i) :
    (∀ t, 0 ≤ t → ∀ i, 0 < u t i ∧ u t i ^ L ≤ s i) ∧ ∀ a b, 0 ≤ a → a ≤ b → ∀ i, u a i ≤ u b i := by
  have hL0 : 0 < L := by omega
  have hdef := fun i a b ha hab => aligned_defect hL hp hQ hF i (a := a) (b := b) ha hab
  have hcont : ∀ i t, 0 ≤ t → ContinuousOn (fun τ => u τ i) (Icc 0 t) := fun i t ht =>
    (aligned_isAC hL0 hQ.1 hF.1 i).continuousOn le_rfl ht
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < u t i := by
    intro t ht i
    by_contra hneg
    push Not at hneg
    obtain ⟨t', ht', h1⟩ := intermediate_value_Icc' ht (hcont i t ht) (show (0 : ℝ) ∈ Icc (u t i) (u 0 i) from
      ⟨hneg, (h0 i).1.le⟩)
    have h2 := hdef i 0 t' le_rfl ht'.1
    replace h1 : u t' i = 0 := h1
    rw [h1, zero_pow hL0.ne', sub_zero] at h2
    have h3 : (s i - u 0 i ^ L) ^ 2 < s i ^ 2 :=
      pow_lt_pow_left₀ (by linarith [pow_pos (h0 i).1 L]) (by linarith [(h0 i).2]) two_ne_zero
    linarith
  have hle : ∀ t, 0 ≤ t → ∀ i, u t i ^ L ≤ s i := by
    intro t ht i
    by_contra hgt
    push Not at hgt
    obtain ⟨t', ht', h1⟩ := intermediate_value_Icc ht ((hcont i t ht).pow L)
      (show s i ∈ Icc (u 0 i ^ L) (u t i ^ L) from ⟨(h0 i).2.le, hgt.le⟩)
    have h2 := hdef i t' t ht'.1 ht'.2
    replace h1 : u t' i ^ L = s i := h1
    rw [h1, sub_self, zero_pow two_ne_zero] at h2
    have h3 : 0 < (s i - u t i ^ L) ^ 2 := by
      have : s i - u t i ^ L ≠ 0 := by linarith
      positivity
    linarith
  refine ⟨fun t ht i => ⟨hpos t ht i, hle t ht i⟩, fun a b ha hab i => ?_⟩
  have h1 := hdef i a b ha hab
  have h2 := (pow_le_pow_iff_left₀ (by linarith [hle b (ha.trans hab) i]) (by linarith [hle a ha i]) two_ne_zero).1 h1
  exact (pow_le_pow_iff_left₀ (hpos a ha i).le (hpos b (ha.trans hab) i).le hL0.ne').1 (by linarith)

end

end SchattenPDeepLinearCriticalExponents
