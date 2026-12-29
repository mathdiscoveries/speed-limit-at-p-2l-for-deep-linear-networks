/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import SchattenPDeepLinearCriticalExponents.Chain
public import SchattenPDeepLinearCriticalExponents.Products

/-!
# The gradient inequality

Lemma 1 of the written proof, for `L ≥ 1` and a target of rank `r ≥ 1`: the power `|⟨M, P⟩| ^
(L-1)`, times the smallest nonzero singular value of `M`, is at most `r ^ (L-1)` times the product
of the largest singular values of the gradients of all layers. The proof multiplies the transposed
gradients and compares the trace of a matrix with the norm of its powers.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

theorem sval_mul_zero_le {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ) :
    sval (A * B) 0 ≤ sval A 0 * sval B 0 := by
  simpa using horn A B 1

theorem sval_transpose_zero_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : sval Aᵀ 0 ≤ sval A 0 := by
  conv_lhs => rw [← svd_eq A]
  rw [dec_transpose, sval_zero_dec_le (svdV_orth A) (svdU_orth A) (fun i => sval_nonneg A i) (sval_nonneg A 0)]
  exact fun i => sval_antitone A (Nat.zero_le _)

theorem sval_orth_zero_le {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ} (hU : Uᵀ * U = 1) : sval U 0 ≤ 1 := by
  have h1 := sval_mul_orth_le (1 : Matrix (Fin m) (Fin m) ℝ) hU 0
  rw [Matrix.one_mul] at h1
  exact h1.trans (sval_one_le m 0)

theorem sq_norm_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ a, (A *ᵥ x) a ^ 2 ≤ sval A 0 ^ 2 * ∑ b, x b ^ 2 := by
  obtain ⟨V, h1, h2, h3⟩ := exists_gram_diag A
  have e1 : ∑ a, (A *ᵥ x) a ^ 2 = ∑ i : Fin n, sval A i ^ 2 * (Vᵀ *ᵥ x) i ^ 2 := by
    rw [sq_norm_mulVec, h3, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal]; ring
  rw [e1, Finset.mul_sum]
  calc _ ≤ ∑ i : Fin n, sval A 0 ^ 2 * (Vᵀ *ᵥ x) i ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sval_nonneg A i) (sval_antitone A (Nat.zero_le _)) 2) (sq_nonneg _)
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (bessel h1 x) (sq_nonneg _)

/-- This stands in for the bound of the trace by eigenvalues and of the eigenvalues of a power by its norm. -/
theorem abs_trace_pow_le {r : ℕ} (hr : 0 < r) (A : Matrix (Fin r) (Fin r) ℝ) (k : ℕ) :
    |A.trace| ^ k ≤ r ^ k * sval (A ^ k) 0 := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  set B : Matrix (Fin r) (Fin r) ℂ := A.map (algebraMap ℝ ℂ) with hB
  have htr : B.trace = (A.trace : ℂ) := by simp [hB, Matrix.trace]
  have hcard : Multiset.card B.charpoly.roots = r := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne : B.charpoly.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image _ (fun z : ℂ => ‖z‖) hne
  rw [Multiset.mem_toFinset] at hμ
  have h1 : |A.trace| ≤ r * ‖μ‖ := by
    have h2 : ‖B.trace‖ ≤ r * ‖μ‖ := by
      rw [Matrix.trace_eq_sum_roots_charpoly]
      refine (norm_multiset_sum_le _).trans ?_
      have h3 := Multiset.sum_le_card_nsmul (B.charpoly.roots.map fun z => ‖z‖) ‖μ‖ (by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
        exact hmax z (Multiset.mem_toFinset.2 hz))
      rwa [Multiset.card_map, hcard, nsmul_eq_mul] at h3
    rwa [htr, Complex.norm_real] at h2
  have h4 : ((Matrix.scalar (Fin r) μ) - B).det = 0 := by
    have := (Polynomial.mem_roots'.1 hμ).2
    rwa [Polynomial.IsRoot.def, Matrix.eval_charpoly] at this
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h4
  have hx1 : B *ᵥ x = μ • x := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hx
    rw [← hx, Matrix.scalar_apply]
    ext i
    simp [Matrix.mulVec_diagonal]
  have hx2 : ∀ k : ℕ, (B ^ k) *ᵥ x = μ ^ k • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hx1, smul_smul, pow_succ]
  have hBk : B ^ k = (A ^ k).map (algebraMap ℝ ℂ) := by
    rw [hB]; exact (map_pow (algebraMap ℝ ℂ).mapMatrix A k).symm
  have hentry : ∀ i, ‖((B ^ k) *ᵥ x) i‖ ^ 2 =
      ((A ^ k) *ᵥ fun j => (x j).re) i ^ 2 + ((A ^ k) *ᵥ fun j => (x j).im) i ^ 2 := by
    intro i
    rw [hBk, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.im_sum]
    simp [sq]
  have h5 : (‖μ‖ ^ k) ^ 2 * ∑ i, ‖x i‖ ^ 2 ≤ sval (A ^ k) 0 ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
    have e1 : (‖μ‖ ^ k) ^ 2 * ∑ i, ‖x i‖ ^ 2 = ∑ i, ‖((B ^ k) *ᵥ x) i‖ ^ 2 := by
      rw [Finset.mul_sum, hx2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, mul_pow]
    have e2 : ∑ i, ‖x i‖ ^ 2 = ∑ i, (x i).re ^ 2 + ∑ i, (x i).im ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [e1, Finset.sum_congr rfl fun i _ => hentry i, Finset.sum_add_distrib, e2, mul_add]
    exact add_le_add (sq_norm_mulVec_le _ _) (sq_norm_mulVec_le _ _)
  have h6 : 0 < ∑ i, ‖x i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
      have : 0 < ‖x i‖ := norm_pos_iff.2 hi
      positivity⟩
  have h7 : ‖μ‖ ^ k ≤ sval (A ^ k) 0 :=
    (pow_le_pow_iff_left₀ (by positivity) (sval_nonneg _ _) two_ne_zero).1 (le_of_mul_le_mul_right h5 h6)
  calc |A.trace| ^ k ≤ (r * ‖μ‖) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
    _ = r ^ k * ‖μ‖ ^ k := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The product `G_1ᵀ ⋯ G_kᵀ` of the first `k` transposed gradients. The written proof writes it as a
concatenation of words. -/
def gradProd (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (k : Fin (L + 1)) :
    Matrix (Fin (h 0)) (Fin (h k)) ℝ :=
  Fin.induction (motive := fun k => Matrix (Fin (h 0)) (Fin (h k)) ℝ) 1 (fun l Q => Q * (grad R W l)ᵀ) k

theorem gradProd_succ (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    gradProd R W l.succ = gradProd R W l.castSucc * (grad R W l)ᵀ := rfl

theorem gradProd_eq (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    gradProd R W l.succ = (Rᵀ * net W) ^ (l : ℕ) * Rᵀ * suf W l.succ := by
  have hg : ∀ l : Fin L, (grad R W l)ᵀ = pre W l.castSucc * Rᵀ * suf W l.succ := fun l => by
    rw [grad, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  obtain ⟨n, hn⟩ := l
  induction n with
  | zero =>
    obtain ⟨L, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
    rw [gradProd_succ, hg]
    have h1 : ∀ k : Fin (L + 1 + 1), k = 0 → gradProd R W k * pre W k = 1 := by
      rintro _ rfl
      exact Matrix.one_mul 1
    rw [Matrix.mul_assoc (pre W _), ← Matrix.mul_assoc (gradProd R W _), h1 (⟨0, hn⟩ : Fin (L + 1)).castSucc rfl, pow_zero, Matrix.one_mul,
      Matrix.one_mul]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 : (⟨n, by omega⟩ : Fin L).succ = (⟨n + 1, hn⟩ : Fin L).castSucc := rfl
    rw [gradProd_succ, hg]
    rw [h2] at h1
    rw [h1]
    calc _ = (Rᵀ * net W) ^ n * (Rᵀ * (suf W (⟨n + 1, hn⟩ : Fin L).castSucc * pre W (⟨n + 1, hn⟩ : Fin L).castSucc)) *
          Rᵀ * suf W (⟨n + 1, hn⟩ : Fin L).succ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [suf_mul_pre, ← pow_succ]

theorem sval_gradProd_le (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (k : Fin (L + 1)) :
    sval (gradProd R W k) 0 ≤ ∏ l : Fin L, if l.castSucc < k then sval (grad R W l) 0 else 1 := by
  induction k using Fin.induction with
  | zero =>
    have h1 : gradProd R W 0 = 1 := rfl
    rw [h1]
    simpa using sval_one_le (h 0) 0
  | succ l ih =>
    rw [gradProd_succ]
    refine (sval_mul_zero_le _ _).trans ?_
    have e : (∏ j : Fin L, if j.castSucc < l.succ then sval (grad R W j) 0 else 1) =
        (∏ j : Fin L, if j.castSucc < l.castSucc then sval (grad R W j) 0 else 1) * sval (grad R W l) 0 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase (f := fun j : Fin L => if j.castSucc < l.castSucc then sval (grad R W j) 0 else 1)
          Finset.univ (h := Finset.mem_univ l)]
      have e1 : ∀ j ∈ Finset.univ.erase l, (if j.castSucc < l.succ then sval (grad R W j) 0 else 1) =
          if j.castSucc < l.castSucc then sval (grad R W j) 0 else 1 := by
        intro j hj
        have h1 : j ≠ l := Finset.ne_of_mem_erase hj
        have h2 : j.castSucc < l.succ ↔ j.castSucc < l.castSucc := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          have : (j : ℕ) ≠ l := fun e => h1 (Fin.ext e)
          omega
        simp only [h2]
      rw [Finset.prod_congr rfl e1]
      simp only [Fin.castSucc_lt_succ, ite_true, lt_irrefl, ite_false]
      ring
    rw [e]
    exact mul_le_mul ih (sval_transpose_zero_le _) (sval_nonneg _ _)
      (Finset.prod_nonneg fun j _ => by split_ifs <;> [exact sval_nonneg _ _; exact zero_le_one])

/-- **The gradient inequality**, a version of Lemma 1 of the written proof with largest singular values in
place of Frobenius norms and with the factor `r ^ (L-1)` in place of `r ^ (L-2)`. -/
theorem gradient_inequality (hL : 0 < L) {r : ℕ} (hr : 0 < r) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (W : Layers h) :
    s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ * |frob M (net W)| ^ (L - 1) ≤
      r ^ (L - 1) * ∏ l, sval (grad M W l) 0 := by
  obtain ⟨hU, hV, hs, hpos, hMe⟩ := hM
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set σ := s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hσ : 0 < σ := hpos _
  have hσle : ∀ i, σ ≤ s i := fun i => hs (Fin.mk_le_mk.2 (by omega))
  have hMt : Mᵀ = V * Matrix.diagonal s * Uᵀ := by
    rw [hMe, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hVV : V * (Vᵀ * Mᵀ) = Mᵀ := by
    rw [hMt, ← Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, Matrix.mul_assoc]
  set N : Matrix (Fin (h 0)) (Fin (h 0)) ℝ := Mᵀ * net W with hN
  set A : Matrix (Fin r) (Fin r) ℝ := Vᵀ * N * V with hA
  have hVN : V * (Vᵀ * N) = N := by rw [hN, ← Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc V, hVV]
  have htr : A.trace = frob M (net W) := by
    rw [hA, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hVN,
      frob]
  have hpow : ∀ k : ℕ, A ^ k = Vᵀ * N ^ k * V := by
    intro k
    induction k with
    | zero => simp [hV]
    | succ k ih =>
      rw [pow_succ, ih, hA]
      calc Vᵀ * N ^ k * V * (Vᵀ * N * V) = Vᵀ * N ^ k * (V * (Vᵀ * N)) * V := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVN, pow_succ, ← Matrix.mul_assoc Vᵀ]
  have hVs : V = Mᵀ * (U * Matrix.diagonal (fun i => (s i)⁻¹)) := by
    rw [hMt]
    calc V = V * (Matrix.diagonal s * Matrix.diagonal fun i => (s i)⁻¹) := by
          rw [Matrix.diagonal_mul_diagonal]
          simp [fun i => mul_inv_cancel₀ (hpos i).ne']
      _ = V * Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal fun i => (s i)⁻¹ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hAk : A ^ K = Vᵀ * (gradProd M W (Fin.last (K + 1)) * (U * Matrix.diagonal fun i => (s i)⁻¹)) := by
    have h1 := gradProd_eq M W (Fin.last K)
    rw [Fin.succ_last, suf_last, Matrix.mul_one, Fin.val_last] at h1
    rw [hpow, h1]
    conv_lhs => rw [hVs]
    rw [← hVs]
    simp only [Matrix.mul_assoc]
    rw [← hVs]
  have hD : sval (U * Matrix.diagonal fun i => (s i)⁻¹) 0 ≤ σ⁻¹ := by
    have h1 : U * Matrix.diagonal (fun i => (s i)⁻¹) = dec U (fun i => (s i)⁻¹) 1 := by simp [dec]
    rw [h1, sval_zero_dec_le hU (by simp) (fun i => (inv_pos.2 (hpos i)).le) (inv_pos.2 hσ).le]
    exact fun i => inv_anti₀ hσ (hσle i)
  have hP : sval (gradProd M W (Fin.last (K + 1))) 0 ≤ ∏ l, sval (grad M W l) 0 := by
    refine (sval_gradProd_le M W _).trans (le_of_eq (Finset.prod_congr rfl fun l _ => ?_))
    rw [ite_eq_left (Fin.castSucc_lt_last l)]
  have hP0 : 0 ≤ ∏ l, sval (grad M W l) 0 := Finset.prod_nonneg fun _ _ => sval_nonneg _ _
  have h2 : sval (A ^ K) 0 ≤ (∏ l, sval (grad M W l) 0) * σ⁻¹ := by
    rw [hAk]
    calc _ ≤ sval Vᵀ 0 * (sval (gradProd M W (Fin.last (K + 1))) 0 *
            sval (U * Matrix.diagonal fun i => (s i)⁻¹) 0) :=
          (sval_mul_zero_le _ _).trans (mul_le_mul_of_nonneg_left (sval_mul_zero_le _ _) (sval_nonneg _ _))
      _ ≤ 1 * ((∏ l, sval (grad M W l) 0) * σ⁻¹) := by
          refine mul_le_mul ((sval_transpose_zero_le V).trans (sval_orth_zero_le hV)) ?_
            (mul_nonneg (sval_nonneg _ _) (sval_nonneg _ _)) zero_le_one
          exact mul_le_mul hP hD (sval_nonneg _ _) hP0
      _ = _ := one_mul _
  have h3 := abs_trace_pow_le hr A K
  rw [htr] at h3
  calc σ * |frob M (net W)| ^ K ≤ σ * (r ^ K * ((∏ l, sval (grad M W l) 0) * σ⁻¹)) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hσ.le
    _ = _ := by field_simp

end SchattenPDeepLinearCriticalExponents
