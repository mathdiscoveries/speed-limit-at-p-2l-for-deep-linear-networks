/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Cutoff
public import SchattenPDeepLinearCriticalExponents.Potential

/-!
# Gradients of block diagonal weights

The block structure used in Lemma 9 of the written proof, expressed through the reflections of a
frame with orthonormal columns. If the target commutes with the reflections, so does the gradient.
If the target also vanishes on the complement of the first frame, then for block diagonal weights
the second block of the gradient is of order `2 L - 1` in the second blocks of the weights.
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

/-- The change of basis by the reflections of the frame, applied to all layers. -/
def conjL (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (W : Layers h) : Layers h :=
  fun l => refl (Q l.succ) * lay W l * refl (Q l.castSucc)

variable {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ}

theorem lay_conjL (W : Layers h) (l : Fin L) : lay (conjL Q W) l = refl (Q l.succ) * lay W l * refl (Q l.castSucc) := rfl

theorem pre_conjL (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (W : Layers h) (k : Fin (L + 1)) :
    pre (conjL Q W) k = refl (Q k) * pre W k * refl (Q 0) := by
  induction k using Fin.induction with
  | zero => rw [pre_zero, pre_zero, Matrix.mul_one, refl_mul_self (hQ 0)]
  | succ l ih =>
    rw [pre_succ, pre_succ, ih, lay_conjL]
    calc _ = refl (Q l.succ) * lay W l * (refl (Q l.castSucc) * refl (Q l.castSucc)) * (pre W l.castSucc * refl (Q 0)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [refl_mul_self (hQ _), Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem suf_conjL (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (W : Layers h) (k : Fin (L + 1)) :
    suf (conjL Q W) k = refl (Q (Fin.last L)) * suf W k * refl (Q k) := by
  induction k using Fin.reverseInduction with
  | last => rw [suf_last, suf_last, Matrix.mul_one, refl_mul_self (hQ _)]
  | cast l ih =>
    rw [suf_castSucc, suf_castSucc, ih, lay_conjL]
    calc _ = refl (Q (Fin.last L)) * suf W l.succ * (refl (Q l.succ) * refl (Q l.succ)) * (lay W l * refl (Q l.castSucc)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [refl_mul_self (hQ _), Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The symmetry of the flow behind the off-diagonal part of Lemma 9. -/
theorem grad_conjL (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : refl (Q (Fin.last L)) * M * refl (Q 0) = M) (c : ℝ) (W : Layers h) (l : Fin L) :
    grad (res M c (conjL Q W)) (conjL Q W) l = refl (Q l.succ) * grad (res M c W) W l * refl (Q l.castSucc) := by
  have h1 : res M c (conjL Q W) = refl (Q (Fin.last L)) * res M c W * refl (Q 0) := by
    rw [res, res, net_eq_pre, pre_conjL hQ, Matrix.mul_sub, Matrix.sub_mul, hM, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [grad, grad, h1, pre_conjL hQ, suf_conjL hQ]
  simp only [Matrix.transpose_mul, refl_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (refl (Q (Fin.last L))) (refl (Q (Fin.last L))), refl_mul_self (hQ _), Matrix.one_mul,
    ← Matrix.mul_assoc (refl (Q 0)) (refl (Q 0)), refl_mul_self (hQ _), Matrix.one_mul]

/-- The projection onto the complement of the columns of `Q`. -/
def cop {m : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin m) ℝ := 1 - Q * Qᵀ

theorem cop_eq {m : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ) : cop Q = (1 / 2 : ℝ) • (1 - refl Q) := by
  rw [cop, refl]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem cop_transpose {m : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ) : (cop Q)ᵀ = cop Q := by
  rw [cop, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]

theorem frame_cop {m : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) : Qᵀ * cop Q = 0 := by
  rw [cop, Matrix.mul_sub, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_one, sub_self]

theorem cop_mul_self {m : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) : cop Q * cop Q = cop Q := by
  have h1 : cop Q * cop Q = (1 - Q * Qᵀ) * cop Q := rfl
  rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, frame_cop hQ, Matrix.mul_zero, sub_zero]

theorem comm_of_conj {m n : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ} {Q' : Matrix (Fin n) (Fin r) ℝ} (hQ' : Q'ᵀ * Q' = 1)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : refl Q * A * refl Q' = A) : cop Q * A = A * cop Q' := by
  have h1 : refl Q * A = A * refl Q' := by
    conv_rhs => rw [← hA]
    rw [Matrix.mul_assoc, refl_mul_self hQ', Matrix.mul_one]
  rw [cop_eq, cop_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, h1, Matrix.one_mul, Matrix.mul_one]

theorem pre_cop (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {W : Layers h} (hW : conjL Q W = W) {b : ℝ}
    (hb : ∀ l, nF (lay W l * cop (Q l.castSucc)) ≤ b) (k : Fin (L + 1)) :
    cop (Q k) * pre W k = pre W k * cop (Q 0) ∧ nF (pre W k * cop (Q 0)) ≤ nF (cop (Q 0)) * b ^ (k : ℕ) := by
  have hlay : ∀ l, refl (Q l.succ) * lay W l * refl (Q l.castSucc) = lay W l := fun l =>
    (lay_conjL (Q := Q) W l).symm.trans (by rw [hW])
  induction k using Fin.induction with
  | zero => rw [pre_zero, Matrix.mul_one, Matrix.one_mul]; exact ⟨rfl, by simp⟩
  | succ l ih =>
    have h1 := comm_of_conj (hQ l.castSucc) (hlay l)
    have h2 : pre W l.succ * cop (Q 0) = lay W l * cop (Q l.castSucc) * (pre W l.castSucc * cop (Q 0)) := by
      rw [pre_succ, Matrix.mul_assoc, ← ih.1, Matrix.mul_assoc, ← Matrix.mul_assoc (cop (Q l.castSucc)) (cop _),
        cop_mul_self (hQ _)]
    have hb0 : 0 ≤ b := (nF_nonneg _).trans (hb l)
    refine ⟨?_, ?_⟩
    · rw [pre_succ, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ih.1, ← Matrix.mul_assoc]
    · rw [h2, Fin.val_succ, pow_succ]
      refine (nF_mul _ _).trans ((mul_le_mul (hb l) ih.2 (nF_nonneg _) hb0).trans (le_of_eq ?_))
      rw [Fin.val_castSucc]; ring

theorem suf_cop (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {W : Layers h} (hW : conjL Q W = W) {b : ℝ}
    (hb : ∀ l, nF (lay W l * cop (Q l.castSucc)) ≤ b) (k : Fin (L + 1)) :
    nF (suf W k * cop (Q k)) ≤ nF (cop (Q (Fin.last L))) * b ^ (L - (k : ℕ)) := by
  have hlay : ∀ l, refl (Q l.succ) * lay W l * refl (Q l.castSucc) = lay W l := fun l =>
    (lay_conjL (Q := Q) W l).symm.trans (by rw [hW])
  induction k using Fin.reverseInduction with
  | last => rw [suf_last, Matrix.one_mul]; simp
  | cast l ih =>
    have h1 := comm_of_conj (hQ l.castSucc) (hlay l)
    have h2 : suf W l.castSucc * cop (Q l.castSucc) = suf W l.succ * cop (Q l.succ) * (lay W l * cop (Q l.castSucc)) := by
      rw [suf_castSucc, Matrix.mul_assoc, Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc (cop (Q l.succ)),
        cop_mul_self (hQ _)]
    have hb0 : 0 ≤ b := (nF_nonneg _).trans (hb l)
    have h3 : L - (l.castSucc : ℕ) = L - (l.succ : ℕ) + 1 := by
      have := l.isLt
      rw [Fin.val_castSucc, Fin.val_succ]; omega
    rw [h2, h3, pow_succ]
    refine (nF_mul _ _).trans ((mul_le_mul ih (hb l) (nF_nonneg _) (mul_nonneg (nF_nonneg _) (pow_nonneg hb0 _))).trans
      (le_of_eq ?_))
    ring

/-- The second block of the gradient in Lemma 9, small of high order. -/
theorem grad_block (hL : 0 < L) (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hM : M * cop (Q 0) = 0) {W : Layers h} (hW : conjL Q W = W) {b : ℝ}
    (hb : ∀ l, nF (lay W l * cop (Q l.castSucc)) ≤ b) (l : Fin L) :
    nF (cop (Q l.succ) * grad (res M 1 W) W l * cop (Q l.castSucc)) ≤
      nF (cop (Q (Fin.last L))) * nF (cop (Q 0)) * nF (cop (Q 0)) * b ^ (2 * L - 1) := by
  have hb0 : 0 ≤ b := (nF_nonneg _).trans (hb l)
  obtain ⟨h1, h2⟩ := pre_cop hQ hW hb l.castSucc
  have h3 := (pre_cop hQ hW hb (Fin.last L)).2
  have h4 := suf_cop hQ hW hb l.succ
  have h5 : cop (Q l.succ) * grad (res M 1 W) W l * cop (Q l.castSucc) =
      (suf W l.succ * cop (Q l.succ))ᵀ * (-(net W * cop (Q 0))) * (pre W l.castSucc * cop (Q 0))ᵀ := by
    have h6 : res M 1 W * cop (Q 0) = -(net W * cop (Q 0)) := by
      rw [res, one_smul, Matrix.sub_mul, hM, zero_sub]
    have h7 : (pre W l.castSucc)ᵀ * cop (Q l.castSucc) = cop (Q 0) * (pre W l.castSucc)ᵀ := by
      have := congrArg Matrix.transpose h1
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, cop_transpose, cop_transpose] at this
    calc _ = (cop (Q l.succ) * (suf W l.succ)ᵀ) * res M 1 W * ((pre W l.castSucc)ᵀ * cop (Q l.castSucc)) := by
          rw [grad]; simp only [Matrix.mul_assoc]
      _ = (cop (Q l.succ) * (suf W l.succ)ᵀ) * res M 1 W * ((cop (Q 0) * cop (Q 0)) * (pre W l.castSucc)ᵀ) := by
          rw [h7, cop_mul_self (hQ 0)]
      _ = (cop (Q l.succ) * (suf W l.succ)ᵀ) * (res M 1 W * cop (Q 0)) * (cop (Q 0) * (pre W l.castSucc)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h6, Matrix.transpose_mul, Matrix.transpose_mul, cop_transpose, cop_transpose]
  rw [h5]
  refine (nF_mul _ _).trans ?_
  have h8 : nF (-(net W * cop (Q 0))) = nF (net W * cop (Q 0)) := by
    rw [← neg_one_smul ℝ, nF_smul, abs_neg, abs_one, one_mul]
  have h9 := (nF_mul (suf W l.succ * cop (Q l.succ))ᵀ (-(net W * cop (Q 0))))
  rw [nF_transpose, h8, net_eq_pre] at h9
  rw [nF_transpose]
  have h10 := h9.trans (mul_le_mul h4 h3 (nF_nonneg _) (mul_nonneg (nF_nonneg _) (pow_nonneg hb0 _)))
  refine (mul_le_mul h10 h2 (nF_nonneg _) (by have := nF_nonneg (cop (Q 0)); have := nF_nonneg (cop (Q (Fin.last L))); positivity)).trans
    (le_of_eq ?_)
  have h11 : 2 * L - 1 = (L - (l.succ : ℕ)) + ((Fin.last L : Fin (L + 1)) : ℕ) + (l.castSucc : ℕ) := by
    have := l.isLt
    rw [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega
  rw [h11, pow_add, pow_add]
  ring

end

end SchattenPDeepLinearCriticalExponents
