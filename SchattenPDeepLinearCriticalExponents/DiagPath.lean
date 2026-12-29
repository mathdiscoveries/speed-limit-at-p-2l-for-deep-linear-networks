/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Unstable

/-!
# Explicit diagonal solutions

Norms of matrices that are diagonal in a frame with entries of any sign, curves of diagonal weights,
and the two explicit solutions of the flow for `L ≥ 2` used in Theorem A of the written proof: rays
through a member of `K` for `p > 1`, and entries that grow with speed one for `p = ∞`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

/-- A sign that is never zero. -/
def sg (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sg_mul_self (x : ℝ) : sg x * sg x = 1 := by unfold sg; split_ifs <;> norm_num

theorem sg_mul_abs (x : ℝ) : sg x * |x| = x := by
  unfold sg
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem dec_signed {m n : ℕ} {U : Matrix (Fin m) (Fin k) ℝ} (hU : Uᵀ * U = 1) (a : Fin k → ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    (U * Matrix.diagonal fun i => sg (a i))ᵀ * (U * Matrix.diagonal fun i => sg (a i)) = 1 ∧
      dec U a V = dec (U * Matrix.diagonal fun i => sg (a i)) (fun i => |a i|) V := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    simp [sg_mul_self]
  · rw [dec, dec, Matrix.mul_assoc U (Matrix.diagonal fun i => sg (a i)), Matrix.diagonal_mul_diagonal]
    simp only [sg_mul_abs]

theorem schatten_dec_abs {m n : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {U : Matrix (Fin m) (Fin k) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (a : Fin k → ℝ) :
    schatten p (dec U a V) = (∑ i, |a i| ^ p.toReal) ^ (1 / p.toReal) := by
  obtain ⟨h1, h2⟩ := dec_signed hU a V
  rw [h2, schatten_dec hp hp' h1 hV fun i => abs_nonneg _]

theorem dnorm_dec_abs {m n : ℕ} {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {U : Matrix (Fin m) (Fin k) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (a : Fin k → ℝ) :
    dnorm p (dec U a V) = (∑ i, |a i| ^ (p.toReal / (p.toReal - 1))) ^ ((p.toReal - 1) / p.toReal) := by
  obtain ⟨h1, h2⟩ := dec_signed hU a V
  rw [h2, dnorm_dec hp hp' h1 hV fun i => abs_nonneg _]

theorem hasDerivAt_diagLayers (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) {v : ℝ → Fin L → Fin k → ℝ}
    {v' : Fin L → Fin k → ℝ} {t : ℝ} (hv : ∀ l i, HasDerivAt (fun s => v s l i) (v' l i) t) (l : Fin L)
    (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) :
    HasDerivAt (fun s => diagLayers Q (v s) l i j) (diagLayers Q v' l i j) t := by
  have e : ∀ w : Fin L → Fin k → ℝ, diagLayers Q w l i j = ∑ a, Q l.succ i a * w l a * Q l.castSucc j a :=
    fun w => dec_apply _ _ _ _ _
  simp only [e]
  exact HasDerivAt.fun_sum fun a _ => ((hv l a).const_mul _).mul_const _

theorem velocity_diagLayers (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) {v : ℝ → Fin L → Fin k → ℝ}
    {v' : Fin L → Fin k → ℝ} {t : ℝ} (hv : ∀ l i, HasDerivAt (fun s => v s l i) (v' l i) t) :
    velocity (fun s => diagLayers Q (v s)) t = diagLayers Q v' := by
  funext l i j
  exact (hasDerivAt_diagLayers Q hv l i j).deriv

theorem continuous_diagLayers' {X : Type*} [TopologicalSpace X]
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) {v : X → Fin L → Fin k → ℝ}
    (hv : ∀ l i, Continuous fun x => v x l i) : Continuous fun x => diagLayers Q (v x) := by
  refine continuous_pi fun l => continuous_pi fun i => continuous_pi fun j => ?_
  have : (fun x => diagLayers Q (v x) l i j) = fun x => ∑ a, Q l.succ i a * v x l a * Q l.castSucc j a := by
    ext x; exact dec_apply _ _ _ _ _
  rw [this]
  exact continuous_finsetSum _ fun a _ => (continuous_const.mul (hv l a)).mul continuous_const

/-- The diagonal weights as a linear map. -/
def diagLin (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) : (Fin L → Fin k → ℝ) →ₗ[ℝ] Layers h where
  toFun := diagLayers Q
  map_add' v w := by
    funext l i j
    have e : ∀ w : Fin L → Fin k → ℝ, diagLayers Q w l i j = ∑ a, Q l.succ i a * w l a * Q l.castSucc j a :=
      fun w => dec_apply _ _ _ _ _
    simp only [Pi.add_apply, e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  map_smul' c w := by
    funext l i j
    have e : ∀ w : Fin L → Fin k → ℝ, diagLayers Q w l i j = ∑ a, Q l.succ i a * w l a * Q l.castSucc j a :=
      fun w => dec_apply _ _ _ _ _
    simp only [Pi.smul_apply, e, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem diagLin_apply (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (w : Fin L → Fin k → ℝ) :
    diagLin Q w = diagLayers Q w := rfl

theorem isPath_diagLayers (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) {v : ℝ → Fin L → Fin k → ℝ}
    {K : ℝ≥0} (hv : LipschitzWith K v) : IsPath fun t => diagLayers Q (v t) := by
  have h1 : LipschitzWith ‖LinearMap.toContinuousLinearMap (diagLin Q)‖₊ (diagLin Q) :=
    (LinearMap.toContinuousLinearMap (diagLin Q)).lipschitzWith
  exact isPath_of_lipschitz (h1.comp hv)

/-- Recovers the entries of diagonal weights. -/
theorem diag_entry {m n : ℕ} {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (a : Fin k → ℝ) (i : Fin k) : ∑ x, ∑ y, U x i * dec U a V x y * V y i = a i := by
  have h1 : (Uᵀ * dec U a V * V) i i = a i := by
    rw [Matrix.mul_assoc, dec_mul_frame hV, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.diagonal_apply_eq]
  rw [← h1, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem diagLayers_injective {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : ∀ j, (Q j)ᵀ * Q j = 1)
    {v w : Fin L → Fin k → ℝ} (hvw : diagLayers Q v = diagLayers Q w) : v = w := by
  funext l i
  have h1 : dec (Q l.succ) (v l) (Q l.castSucc) = dec (Q l.succ) (w l) (Q l.castSucc) := congrFun hvw l
  rw [← diag_entry (hQ l.succ) (hQ l.castSucc) (v l) i, h1, diag_entry (hQ l.succ) (hQ l.castSucc)]

/-- Lets the results on frames of singular vectors apply to the residual. -/
theorem frame_res (hL : 0 < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M d Q) (c : ℝ)
    (v : Fin L → Fin k → ℝ) : IsSingularFrame (res M c (diagLayers Q v)) (fun i => d i - c * ∏ l, v l i) Q := by
  obtain ⟨h1, h2⟩ := frame_sub hQ.1 hQ.2.1 hQ.2.2 c fun i => ∏ l, v l i
  rw [res, net_diag hL hQ.1]
  exact ⟨hQ.1, h1, h2⟩

theorem grad_res_diag (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M d Q) (c : ℝ)
    (v : Fin L → Fin k → ℝ) (l : Fin L) :
    grad (res M c (diagLayers Q v)) (diagLayers Q v) l =
      dec (Q l.succ) (fun i => (d i - c * ∏ j, v j i) * ∏ j ∈ Finset.univ.erase l, v j i) (Q l.castSucc) := by
  have h1 := frame_res (by omega) hQ c v
  exact grad_diag hL h1.1 h1.2.1 h1.2.2 v l

/-- The solutions for `p = 2 L` and for equal singular values in Theorem A. -/
theorem ray_flow (hL : 2 ≤ L) {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {V : Layers h} (hV : V ∈ criticalSet p M) {T : ℝ} (hT : 0 < T) (hnet : T ^ L • net V = M) {ε : ℝ}
    (hε : 0 ≤ ε) (hεT : ε ≤ T) : Flow p M fun t => min (ε + t) T • V := by
  have hL0 : 0 < L := by omega
  obtain ⟨h1, h2⟩ := (mem_criticalSet_iff hL0 hp).1 hV
  rw [flow_iff_gflow]
  refine ⟨isPath_of_lipschitz (K := ‖V‖₊) ?_, ?_⟩
  · have h3 : LipschitzWith 1 fun t : ℝ => min (ε + t) T := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      have := abs_min_sub_min_le_max (ε + x) T (ε + y) T
      simpa using this
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
    have := h3.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  · have hne : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), t ≠ T - ε :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := volume) (T - ε)))
    filter_upwards [hne, ae_pos] with t ht ht0
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hx : 0 < ε + t := by linarith
      have hvel : velocity (fun t => min (ε + t) T • V) t = V := by
        funext l i j
        have h4 : HasDerivAt (fun s => (min (ε + s) T • V) l i j) (V l i j) t := by
          have h5 : HasDerivAt (fun s => (ε + s) * V l i j) (1 * V l i j) t :=
            ((hasDerivAt_id t).const_add ε).mul_const _
          rw [one_mul] at h5
          refine h5.congr_of_eventuallyEq ?_
          filter_upwards [gt_mem_nhds hlt] with s hs
          change min (ε + s) T * V l i j = _
          rw [min_eq_left (by linarith)]
        exact h4.deriv
      rw [hvel]
      have hmin : min (ε + t) T = ε + t := min_eq_left (by linarith)
      simp only [hmin]
      refine (forall_isSteepest_iff hp M 1 _ V).2 ⟨fun l => (h2 l).1, ?_⟩
      have h6 : res M 1 ((ε + t) • V) = (1 - ((ε + t) / T) ^ L) • M := by
        rw [res, net_smul, one_smul, sub_smul, one_smul]
        congr 1
        conv_rhs => rw [← hnet]
        rw [smul_smul, div_pow, div_mul_cancel₀ _ (pow_pos hT L).ne']
      have h7 : 0 ≤ 1 - ((ε + t) / T) ^ L :=
        sub_nonneg.2 (pow_le_one₀ (by positivity) ((div_le_one hT).2 (by linarith)))
      rw [rate, dpot]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [h6, grad_res_smul, grad_smul, dnorm_smul hp h7, dnorm_smul hp (by positivity), frob_smul_left,
        frob_smul_left, frob_grad_lay]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 l).2 (by positivity)) h7
    · have hvel : velocity (fun t => min (ε + t) T • V) t = 0 := by
        funext l i j
        have h4 : HasDerivAt (fun s => (min (ε + s) T • V) l i j) 0 t := by
          refine (hasDerivAt_const t (T * V l i j)).congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds hgt] with s hs
          change min (ε + s) T * V l i j = _
          rw [min_eq_right (by linarith)]
        exact h4.deriv
      rw [hvel]
      have hmin : min (ε + t) T = T := min_eq_right (by linarith)
      simp only [hmin]
      have h6 : res M 1 (T • V) = 0 := by rw [res, net_smul, hnet, one_smul, sub_self]
      refine (forall_isSteepest_iff hp M 1 _ 0).2 ⟨fun l => ?_, ?_⟩
      · have : lay (0 : Layers h) l = 0 := rfl
        rw [this, schatten_zero (zero_lt_one.trans hp).ne']; exact zero_le_one
      · have h7 : ∀ l, grad (0 : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (T • V) l = 0 := fun l => by
          rw [grad, Matrix.mul_zero, Matrix.zero_mul]
        rw [rate, dpot]
        simp only [h6, h7, dnorm_zero hp, frob_zero_left, le_refl]

/-- The solutions for `p = ∞` in Theorem A. -/
theorem top_flow (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s : Fin k → ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M s Q) {b : Fin k → ℝ}
    (hb : ∀ i, 0 < b i) (hbs : ∀ i, b i ^ L = s i) {ε : ℝ} (hε : 0 ≤ ε) :
    Flow ∞ M fun t => diagLayers Q fun _ i => min (ε + t) (b i) := by
  have hL0 : 0 < L := by omega
  have hp : (1 : ℝ≥0∞) < ∞ := by simp
  rw [flow_iff_gflow]
  refine ⟨isPath_diagLayers Q (v := fun t _ i => min (ε + t) (b i)) (K := 1) ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun l => (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have := abs_min_sub_min_le_max (ε + x) (b i) (ε + y) (b i)
    simpa using this
  · have hne : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ i, t ≠ b i - ε := by
      rw [ae_all_iff]
      exact fun i => ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := volume) (b i - ε)))
    filter_upwards [hne, ae_pos] with t ht ht0
    let e : Fin k → ℝ := fun i => if ε + t < b i then 1 else 0
    have hvel : velocity (fun t => diagLayers Q fun _ i => min (ε + t) (b i)) t = diagLayers Q fun _ => e := by
      refine velocity_diagLayers Q (v := fun t _ i => min (ε + t) (b i)) fun l i => ?_
      rcases lt_or_gt_of_ne (ht i) with hlt | hgt
      · have he : e i = 1 := ite_eq_left (by linarith)
        rw [he]
        refine ((hasDerivAt_id t).const_add ε).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds hlt] with s hs
        exact min_eq_left (by change ε + s ≤ b i; linarith)
      · have he : e i = 0 := ite_eq_right (by linarith)
        rw [he]
        refine (hasDerivAt_const t (b i)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds hgt] with s hs
        exact min_eq_right (by linarith)
    rw [hvel]
    have he0 : ∀ i, 0 ≤ e i := fun i => by simp only [e]; split_ifs <;> norm_num
    refine (forall_isSteepest_iff hp M 1 _ _).2 ⟨fun l => ?_, ?_⟩
    · rw [lay_diagLayers, schatten_top, sval_zero_dec_le (hQ.1 _) (hQ.1 _) he0 zero_le_one]
      intro i
      change (if ε + t < b i then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · rw [rate, dpot]
      refine Finset.sum_le_sum fun l _ => ?_
      have hu : ∀ i, 0 ≤ min (ε + t) (b i) := fun i => le_min (by linarith) (hb i).le
      rw [grad_res_diag hL hQ 1, dnorm_top_dec (hQ.1 _) (hQ.1 _), lay_diagLayers, frob_dec_same (hQ.1 _) (hQ.1 _)]
      · refine Finset.sum_le_sum fun i _ => ?_
        change _ ≤ _ * (if ε + t < b i then (1 : ℝ) else 0)
        split_ifs with hlt
        · rw [mul_one]
        · have h1 : min (ε + t) (b i) = b i := min_eq_right (not_lt.1 hlt)
          rw [h1, mul_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbs, one_mul, sub_self, zero_mul]
      · intro i
        refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ => hu i)
        have := pow_le_pow_left₀ (hu i) (min_le_right (ε + t) (b i)) L
        rw [hbs] at this
        simpa using this

end SchattenPDeepLinearCriticalExponents
