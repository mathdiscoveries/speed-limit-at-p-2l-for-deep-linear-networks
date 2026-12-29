/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Rescale

/-!
# Weights that are diagonal in a frame

Products and gradients of weights that are diagonal with respect to orthonormal columns, one matrix
of columns for every width, in particular (7.1) of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k : ℕ}

/-- The product of the entries before the position `k`. -/
def ppre (z : Fin L → ℝ) (k : Fin (L + 1)) : ℝ := ∏ l : Fin L, if l.castSucc < k then z l else 1

/-- The product of the entries from the position `k` on. -/
def psuf (z : Fin L → ℝ) (k : Fin (L + 1)) : ℝ := ∏ l : Fin L, if k ≤ l.castSucc then z l else 1

theorem ppre_zero (z : Fin L → ℝ) : ppre z 0 = 1 := by simp [ppre]

theorem psuf_last (z : Fin L → ℝ) : psuf z (Fin.last L) = 1 :=
  Finset.prod_eq_one fun l _ => ite_eq_right (not_le.2 (Fin.castSucc_lt_last l))

theorem ppre_last (z : Fin L → ℝ) : ppre z (Fin.last L) = ∏ l, z l :=
  Finset.prod_congr rfl fun l _ => ite_eq_left (Fin.castSucc_lt_last l)

theorem ppre_mul_psuf (z : Fin L → ℝ) (k : Fin (L + 1)) : ppre z k * psuf z k = ∏ l, z l := by
  rw [ppre, psuf, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h1 : l.castSucc < k
  · rw [ite_eq_left h1, ite_eq_right (not_le.2 h1), mul_one]
  · rw [ite_eq_right h1, ite_eq_left (not_lt.1 h1), one_mul]

theorem ppre_succ (z : Fin L → ℝ) (l : Fin L) : ppre z l.succ = z l * ppre z l.castSucc := by
  rw [ppre, ppre, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ← Finset.mul_prod_erase (f := fun j : Fin L => if j.castSucc < l.castSucc then z j else 1)
      Finset.univ (h := Finset.mem_univ l)]
  rw [ite_eq_left Fin.castSucc_lt_succ, ite_eq_right (lt_irrefl _), one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have h1 : (j : ℕ) ≠ l := fun e => Finset.ne_of_mem_erase hj (Fin.ext e)
  have h2 : j.castSucc < l.succ ↔ j.castSucc < l.castSucc := by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
  simp only [h2]

theorem psuf_castSucc (z : Fin L → ℝ) (l : Fin L) : psuf z l.castSucc = psuf z l.succ * z l := by
  rw [psuf, psuf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ← Finset.mul_prod_erase (f := fun j : Fin L => if l.succ ≤ j.castSucc then z j else 1)
      Finset.univ (h := Finset.mem_univ l)]
  rw [ite_eq_left le_rfl, ite_eq_right (not_le.2 Fin.castSucc_lt_succ), one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have h1 : (j : ℕ) ≠ l := fun e => Finset.ne_of_mem_erase hj (Fin.ext e)
  have h2 : l.castSucc ≤ j.castSucc ↔ l.succ ≤ j.castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
  simp only [h2]

theorem ppre_mul_psuf_succ (z : Fin L → ℝ) (l : Fin L) :
    ppre z l.castSucc * psuf z l.succ = ∏ j ∈ Finset.univ.erase l, z j := by
  rw [ppre, psuf, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ite_eq_right (lt_irrefl _), ite_eq_right (not_le.2 Fin.castSucc_lt_succ), one_mul, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have h1 : (j : ℕ) ≠ l := fun e => Finset.ne_of_mem_erase hj (Fin.ext e)
  by_cases h2 : j.castSucc < l.castSucc
  · have h3 : ¬ l.succ ≤ j.castSucc := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h2 ⊢; omega
    rw [ite_eq_left h2, ite_eq_right h3, mul_one]
  · have h3 : l.succ ≤ j.castSucc := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h2 ⊢; omega
    rw [ite_eq_right h2, ite_eq_left h3, one_mul]

variable {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ}

theorem lay_diagLayers (w : Fin L → Fin k → ℝ) (l : Fin L) :
    lay (diagLayers Q w) l = dec (Q l.succ) (w l) (Q l.castSucc) := rfl

theorem dec_mul_frame {m n : ℕ} {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : Bᵀ * B = 1)
    (a : Fin k → ℝ) : dec A a B * B = A * Matrix.diagonal a := by
  rw [dec, Matrix.mul_assoc, hB, Matrix.mul_one]

theorem dec_mul_dec {m n l : ℕ} {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ}
    {C : Matrix (Fin l) (Fin k) ℝ} (hB : Bᵀ * B = 1) (a b : Fin k → ℝ) :
    dec A a B * dec B b C = dec A (fun i => a i * b i) C := by
  rw [dec, dec, dec, ← Matrix.diagonal_mul_diagonal]
  calc _ = A * Matrix.diagonal a * (Bᵀ * B) * Matrix.diagonal b * Cᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hB, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem pre_diag_mul (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (w : Fin L → Fin k → ℝ) (j : Fin (L + 1)) :
    pre (diagLayers Q w) j * Q 0 = Q j * Matrix.diagonal fun i => ppre (fun l => w l i) j := by
  induction j using Fin.induction with
  | zero => simp [pre_zero, ppre_zero]
  | succ l ih =>
    rw [pre_succ, Matrix.mul_assoc, ih, lay_diagLayers, ← Matrix.mul_assoc, dec_mul_frame (hQ _),
      Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [ppre_succ]

theorem suf_diag_mul (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (w : Fin L → Fin k → ℝ) (j : Fin (L + 1)) :
    (Q (Fin.last L))ᵀ * suf (diagLayers Q w) j =
      (Matrix.diagonal fun i => psuf (fun l => w l i) j) * (Q j)ᵀ := by
  induction j using Fin.reverseInduction with
  | last => simp [suf_last, psuf_last]
  | cast l ih =>
    rw [suf_castSucc, ← Matrix.mul_assoc, ih, lay_diagLayers, dec, Matrix.mul_assoc, ← Matrix.mul_assoc (Q l.succ)ᵀ,
      ← Matrix.mul_assoc (Q l.succ)ᵀ, hQ, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [psuf_castSucc]

theorem pre_diag (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (w : Fin L → Fin k → ℝ) (l : Fin L) :
    pre (diagLayers Q w) l.succ = dec (Q l.succ) (fun i => ppre (fun l => w l i) l.succ) (Q 0) := by
  have key : ∀ n (hn : n < L), pre (diagLayers Q w) (⟨n, hn⟩ : Fin L).succ =
      dec (Q (⟨n, hn⟩ : Fin L).succ) (fun i => ppre (fun l => w l i) (⟨n, hn⟩ : Fin L).succ) (Q 0) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have e : ∀ j : Fin (L + 1), j = 0 → ∀ (m : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ),
          dec A a (Q j) * pre (diagLayers Q w) j = dec A a (Q 0) := by
        rintro _ rfl m A a
        exact Matrix.mul_one _
      rw [pre_succ, lay_diagLayers, e (⟨0, hn⟩ : Fin L).castSucc rfl]
      congr 1
      ext i
      have e2 : ppre (fun l => w l i) (⟨0, hn⟩ : Fin L).castSucc = 1 := ppre_zero _
      rw [ppre_succ, e2, mul_one]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 : (⟨n, by omega⟩ : Fin L).succ = (⟨n + 1, hn⟩ : Fin L).castSucc := rfl
      rw [h2] at h1
      rw [pre_succ, h1, lay_diagLayers, dec_mul_dec (hQ _)]
      simp only [ppre_succ]
  exact key l l.2

theorem net_diag (hL : 0 < L) (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (w : Fin L → Fin k → ℝ) :
    net (diagLayers Q w) = dec (Q (Fin.last L)) (fun i => ∏ l, w l i) (Q 0) := by
  have h1 := pre_diag hQ w ⟨L - 1, by omega⟩
  have h2 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
  rw [h2] at h1
  rw [net_eq_pre, h1]
  simp only [ppre_last]

/-- For `R = M` this is the computation in Lemma 4, and for `R = M - P` it is (7.1) of the written proof.
-/
theorem grad_diag (hL : 2 ≤ L) (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {d : Fin k → ℝ} (h1 : R * Q 0 = Q (Fin.last L) * Matrix.diagonal d)
    (h2 : Rᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d) (w : Fin L → Fin k → ℝ) (l : Fin L) :
    grad R (diagLayers Q w) l =
      dec (Q l.succ) (fun i => d i * ∏ j ∈ Finset.univ.erase l, w j i) (Q l.castSucc) := by
  have hs := congrArg Matrix.transpose (suf_diag_mul hQ w l.succ)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.diagonal_transpose] at hs
  have hp := congrArg Matrix.transpose (pre_diag_mul hQ w l.castSucc)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose] at hp
  have fin : ∀ a b c : Fin k → ℝ, (∀ i, a i * b i * c i = d i * ∏ j ∈ Finset.univ.erase l, w j i) →
      Q l.succ * Matrix.diagonal a * (Matrix.diagonal b * (Matrix.diagonal c * (Q l.castSucc)ᵀ)) =
        dec (Q l.succ) (fun i => d i * ∏ j ∈ Finset.univ.erase l, w j i) (Q l.castSucc) := by
    intro a b c habc
    rw [dec, ← Matrix.mul_assoc (Matrix.diagonal b), Matrix.diagonal_mul_diagonal, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal a), Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    simp only [← mul_assoc, habc]
  rcases Nat.eq_zero_or_pos (l : ℕ) with h0 | h0
  · -- the first layer is not the last one
    obtain ⟨l', hl'⟩ : ∃ l' : Fin L, l.succ = l'.castSucc := ⟨⟨l + 1, by omega⟩, rfl⟩
    have hl0 : l.castSucc = 0 := Fin.ext h0
    have hsuf : suf (diagLayers Q w) l.succ =
        dec (Q (Fin.last L)) (fun i => psuf (fun j => w j i) l.succ) (Q l.succ) := by
      have key : ∀ n (hn : n < L), suf (diagLayers Q w) (⟨L - 1 - n, by omega⟩ : Fin L).castSucc =
          dec (Q (Fin.last L)) (fun i => psuf (fun j => w j i) (⟨L - 1 - n, by omega⟩ : Fin L).castSucc)
            (Q (⟨L - 1 - n, by omega⟩ : Fin L).castSucc) := by
        intro n
        induction n with
        | zero =>
          intro hn
          have e : ∀ j : Fin (L + 1), j = Fin.last L → ∀ (m : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ),
              suf (diagLayers Q w) j * dec (Q j) a A = dec (Q (Fin.last L)) a A := by
            rintro _ rfl m A a
            rw [suf_last, Matrix.one_mul]
          have hlast : (⟨L - 1 - 0, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
          rw [suf_castSucc, lay_diagLayers, e _ hlast]
          congr 1
          ext i
          rw [psuf_castSucc, hlast, psuf_last, one_mul]
        | succ n ih =>
          intro hn
          have h3 := ih (by omega)
          have h4 : (⟨L - 1 - (n + 1), by omega⟩ : Fin L).succ = (⟨L - 1 - n, by omega⟩ : Fin L).castSucc :=
            Fin.ext (by simp; omega)
          rw [← h4] at h3
          rw [suf_castSucc, h3, lay_diagLayers, dec_mul_dec (hQ _)]
          simp only [psuf_castSucc]
      have h5 := key (L - 1 - l') (by omega)
      have h6 : (⟨L - 1 - (L - 1 - l'), by omega⟩ : Fin L) = l' := Fin.ext (by simp; omega)
      rw [h6, ← hl'] at h5
      exact h5
    have hprod : ∀ i, d i * ∏ j ∈ Finset.univ.erase l, w j i = psuf (fun j => w j i) l.succ * d i := by
      intro i
      have h3 := ppre_mul_psuf_succ (fun j => w j i) l
      rw [hl0, ppre_zero, one_mul] at h3
      rw [← h3, mul_comm]
    have e : ∀ j : Fin (L + 1), j = 0 → ∀ (m : ℕ) (X : Matrix (Fin m) (Fin (h 0)) ℝ) (A : Matrix (Fin m) (Fin k) ℝ)
        (a : Fin k → ℝ), X = dec A a (Q 0) → X * (pre (diagLayers Q w) j)ᵀ = dec A a (Q j) := by
      rintro _ rfl m X A a rfl
      rw [pre_zero, Matrix.transpose_one, Matrix.mul_one]
    rw [grad]
    refine e _ hl0 _ _ _ _ ?_
    rw [hsuf, dec_transpose, dec, Matrix.mul_assoc]
    have h3 := congrArg Matrix.transpose h2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose] at h3
    rw [h3, dec, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal d),
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    simp only [hprod]
  · obtain ⟨l', hl'⟩ : ∃ l' : Fin L, l.castSucc = l'.succ := ⟨⟨l - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    have hpre : pre (diagLayers Q w) l.castSucc =
        dec (Q l.castSucc) (fun i => ppre (fun j => w j i) l.castSucc) (Q 0) := by
      have h3 := pre_diag hQ w l'
      rwa [← hl'] at h3
    rw [grad, hpre, dec_transpose, dec, Matrix.mul_assoc, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, h1,
      Matrix.mul_assoc (Q (Fin.last L)), Matrix.mul_assoc (Q (Fin.last L)), ← Matrix.mul_assoc, hs, Matrix.mul_assoc (Matrix.diagonal d)]
    refine fin _ _ _ fun i => ?_
    rw [← ppre_mul_psuf_succ (fun j => w j i) l]; ring

theorem frob_dec_frame {R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ}
    (hQ : (Q 0)ᵀ * Q 0 = 1) (h2 : Rᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d) (a : Fin k → ℝ) :
    frob R (dec (Q (Fin.last L)) a (Q 0)) = ∑ i, d i * a i := by
  rw [frob, dec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.mul_assoc (Q 0), Matrix.diagonal_mul_diagonal,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.trace_diagonal]

theorem frob_net_diag (hL : 0 < L) (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {d : Fin k → ℝ} (h2 : Rᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d) (w : Fin L → Fin k → ℝ) :
    frob R (net (diagLayers Q w)) = ∑ i, d i * ∏ l, w l i := by
  rw [net_diag hL hQ, frob_dec_frame (hQ 0) h2]

/-- Lets the results on frames of singular vectors apply to `M - P`. -/
theorem frame_sub (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ}
    (h1 : M * Q 0 = Q (Fin.last L) * Matrix.diagonal d)
    (h2 : Mᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d) (c : ℝ) (a : Fin k → ℝ) :
    (M - c • dec (Q (Fin.last L)) a (Q 0)) * Q 0 =
        Q (Fin.last L) * Matrix.diagonal (fun i => d i - c * a i) ∧
      (M - c • dec (Q (Fin.last L)) a (Q 0))ᵀ * Q (Fin.last L) =
        Q 0 * Matrix.diagonal (fun i => d i - c * a i) := by
  have e : Matrix.diagonal (fun i => d i - c * a i) = Matrix.diagonal d - c • Matrix.diagonal a := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  constructor
  · rw [Matrix.sub_mul, h1, Matrix.smul_mul, dec_mul_frame (hQ 0), e, Matrix.mul_sub, Matrix.mul_smul]
  · rw [Matrix.transpose_sub, Matrix.transpose_smul, dec_transpose, Matrix.sub_mul, h2, Matrix.smul_mul,
      dec_mul_frame (hQ _), e, Matrix.mul_sub, Matrix.mul_smul]

end SchattenPDeepLinearCriticalExponents
