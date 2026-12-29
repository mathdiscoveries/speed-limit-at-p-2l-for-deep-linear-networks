/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import SchattenPDeepLinearCriticalExponents.AffineIntegrable
public import SchattenPDeepLinearCriticalExponents.Sensitivity
public import SchattenPDeepLinearCriticalExponents.MaxStable
public import SchattenPDeepLinearCriticalExponents.GradientIneq

/-!
# Compressed determinants of the gradients

For a target `M = U diag(s) Vᵀ` of rank `r ≥ 1` and an aligned frame, the determinants of the
gradients of the early flow, compressed to the frame, are continuous functions of the weights that
are affine in every single entry. On sets of bounded gradients they bound the `r`-th singular value
of a gradient from below.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

theorem det_rank_one_affine (N : Matrix (Fin r) (Fin r) ℝ) (u v : Fin r → ℝ) :
    ∃ a b : ℝ, ∀ t : ℝ, (N + t • Matrix.vecMulVec u v).det = a + t * b := by
  set C : Matrix (Fin r) Unit ℝ := Matrix.of fun i _ => u i with hC
  set F : ℝ → Matrix (Unit ⊕ Fin r) (Unit ⊕ Fin r) ℝ := fun t => Matrix.fromBlocks 1 (Matrix.of fun _ j => -t * v j) C N with hF
  have h1 : ∀ t, (F t).det = (N + t • Matrix.vecMulVec u v).det := fun t => by
    rw [hF]
    simp only
    rw [Matrix.det_fromBlocks_one₁₁]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hC,
      Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
    ring
  set e₀ : Unit ⊕ Fin r → ℝ := Sum.elim (fun _ => 1) fun _ => 0 with he
  set e₁ : Unit ⊕ Fin r → ℝ := Sum.elim (fun _ => 0) fun j => -v j with he1
  have h2 : ∀ t, F t = (F 0).updateRow (Sum.inl ()) (e₀ + t • e₁) := fun t => by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [hF, he, he1, Matrix.updateRow_apply]
  refine ⟨((F 0).updateRow (Sum.inl ()) e₀).det, ((F 0).updateRow (Sum.inl ()) e₁).det, fun t => ?_⟩
  rw [← h1, h2, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]

/-- One entry of one layer set to `t`. -/
def setEntry (W : Layers h) (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) (t : ℝ) : Layers h :=
  Function.update W l (Function.update (W l) i (Function.update (W l i) j t))

theorem setEntry_ne (W : Layers h) (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) (t : ℝ) {k : Fin L}
    (hk : k ≠ l) : setEntry W l i j t k = W k := Function.update_of_ne hk _ _

theorem lay_setEntry (W : Layers h) (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) (t : ℝ) :
    lay (setEntry W l i j t) l = lay (setEntry W l i j 0) l + t • Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
  ext a b
  simp only [setEntry, Function.update_self, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = j
    · subst hb; simp
    · simp [hb]
  · simp [ha]

theorem suf_setEntry (W : Layers h) (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) (k : Fin (L + 1)) :
    ∃ (S : Matrix (Fin (h (Fin.last L))) (Fin (h k)) ℝ) (x : Fin (h (Fin.last L)) → ℝ) (y : Fin (h k) → ℝ),
      ∀ t, suf (setEntry W l i j t) k = S + t • Matrix.vecMulVec x y := by
  induction k using Fin.reverseInduction with
  | last => exact ⟨1, 0, 0, fun t => by rw [suf_last]; ext a b; simp⟩
  | cast k ih =>
    by_cases hk : k = l
    · subst hk
      have h1 : ∀ t, suf (setEntry W k i j t) k.succ = suf W k.succ := fun t =>
        suf_congr _ fun m hm => setEntry_ne _ _ _ _ _ (by rintro rfl; exact absurd hm (by simp [Fin.le_def]))
      refine ⟨suf W k.succ * lay (setEntry W k i j 0) k, suf W k.succ *ᵥ Pi.single i 1, Pi.single j 1, fun t => ?_⟩
      rw [suf_castSucc, h1, lay_setEntry, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec]
    · obtain ⟨S, x, y, h1⟩ := ih
      refine ⟨S * lay W k, x, y ᵥ* lay W k, fun t => ?_⟩
      have h2 : lay (setEntry W l i j t) k = lay W k := by
        change Matrix.of (setEntry W l i j t k) = _
        rw [setEntry_ne _ _ _ _ _ hk]
      rw [suf_castSucc, h1, h2, Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]

theorem pre_setEntry (W : Layers h) (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) (k : Fin (L + 1)) :
    ∃ (S : Matrix (Fin (h k)) (Fin (h 0)) ℝ) (x : Fin (h k) → ℝ) (y : Fin (h 0) → ℝ),
      ∀ t, pre (setEntry W l i j t) k = S + t • Matrix.vecMulVec x y := by
  induction k using Fin.induction with
  | zero => exact ⟨1, 0, 0, fun t => by rw [pre_zero]; ext a b; simp⟩
  | succ k ih =>
    by_cases hk : k = l
    · subst hk
      have h1 : ∀ t, pre (setEntry W k i j t) k.castSucc = pre W k.castSucc := fun t =>
        pre_congr _ fun m hm => setEntry_ne _ _ _ _ _ (by rintro rfl; exact absurd hm (lt_irrefl _))
      refine ⟨lay (setEntry W k i j 0) k * pre W k.castSucc, Pi.single i 1, Pi.single j 1 ᵥ* pre W k.castSucc, fun t => ?_⟩
      rw [pre_succ, h1, lay_setEntry, Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]
    · obtain ⟨S, x, y, h1⟩ := ih
      refine ⟨lay W k * S, lay W k *ᵥ x, y, fun t => ?_⟩
      have h2 : lay (setEntry W l i j t) k = lay W k := by
        change Matrix.of (setEntry W l i j t k) = _
        rw [setEntry_ne _ _ _ _ _ hk]
      rw [pre_succ, h1, h2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec]

/-- Up to the factor `s_1 ⋯ s_r`, the determinant of the gradient `G_l` of the early flow compressed to the frame `Q`:
the product of `det (Q_Lᵀ W_L ⋯ W_{l+1} Q_l)` and `det (Q_{l-1}ᵀ W_{l-1} ⋯ W_1 Q_0)`, layers counted from `1`. -/
def minor (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (W : Layers h) (l : Fin L) : ℝ :=
  ((Q (Fin.last L))ᵀ * suf W l.succ * Q l.succ).det * ((Q l.castSucc)ᵀ * pre W l.castSucc * Q 0).det

variable (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ)

theorem minor_entryAffine (l : Fin L) : IsEntryAffine fun W : Layers h => minor Q W l := by
  intro k i j W
  change ∃ a b : ℝ, ∀ t : ℝ, minor Q (setEntry W k i j t) l = a + t * b
  have ex : ∀ {m n : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (S : Matrix (Fin m) (Fin n) ℝ)
      (x : Fin m → ℝ) (y : Fin n → ℝ), ∃ a b : ℝ, ∀ t : ℝ, (A * (S + t • Matrix.vecMulVec x y) * B).det = a + t * b := by
    intro m n A B S x y
    obtain ⟨a, b, h1⟩ := det_rank_one_affine (A * S * B) (A *ᵥ x) (y ᵥ* B)
    refine ⟨a, b, fun t => ?_⟩
    rw [← h1, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]
  rcases le_or_gt k l with hkl | hkl
  · have h1 : ∀ t, suf (setEntry W k i j t) l.succ = suf W l.succ := fun t =>
      suf_congr _ fun m hm => setEntry_ne _ _ _ _ _ (by
        rintro rfl
        have := Fin.le_def.1 hm
        have := Fin.le_def.1 hkl
        simp at *; omega)
    obtain ⟨S, x, y, h2⟩ := pre_setEntry W k i j l.castSucc
    obtain ⟨a, b, h3⟩ := ex (Q l.castSucc)ᵀ (Q 0) S x y
    refine ⟨((Q (Fin.last L))ᵀ * suf W l.succ * Q l.succ).det * a, ((Q (Fin.last L))ᵀ * suf W l.succ * Q l.succ).det * b,
      fun t => ?_⟩
    rw [minor, h1, h2, h3]; ring
  · have h1 : ∀ t, pre (setEntry W k i j t) l.castSucc = pre W l.castSucc := fun t =>
      pre_congr _ fun m hm => setEntry_ne _ _ _ _ _ (by
        rintro rfl
        exact absurd (Fin.castSucc_lt_castSucc_iff.1 hm) (not_lt.2 hkl.le))
    obtain ⟨S, x, y, h2⟩ := suf_setEntry W k i j l.succ
    obtain ⟨a, b, h3⟩ := ex (Q (Fin.last L))ᵀ (Q l.succ) S x y
    refine ⟨a * ((Q l.castSucc)ᵀ * pre W l.castSucc * Q 0).det, b * ((Q l.castSucc)ᵀ * pre W l.castSucc * Q 0).det,
      fun t => ?_⟩
    rw [minor, h1, h2, h3]; ring

theorem continuous_minor (l : Fin L) : Continuous fun W : Layers h => minor Q W l :=
  ((continuous_const.matrix_mul (continuous_suf _)).matrix_mul continuous_const).matrix_det.mul
    ((continuous_const.matrix_mul (continuous_pre _)).matrix_mul continuous_const).matrix_det

variable {Q}

theorem minor_frame (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (l : Fin L) : minor Q (diagLayers Q fun _ _ => 1) l = 1 := by
  have h1 := suf_diag_mul hQ (fun _ _ => 1) l.succ
  have h2 := pre_diag_mul hQ (fun _ _ => 1) l.castSucc
  have e1 : ∀ k, psuf (fun _ : Fin L => (1 : ℝ)) k = 1 := fun k => by simp [psuf]
  have e2 : ∀ k, ppre (fun _ : Fin L => (1 : ℝ)) k = 1 := fun k => by simp [ppre]
  simp only [e1] at h1
  simp only [e2] at h2
  rw [minor, h1, Matrix.mul_assoc _ (pre _ _), h2, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Q l.castSucc), hQ, hQ]
  simp

theorem abs_det_eq (A : Matrix (Fin r) (Fin r) ℝ) : |A.det| = ∏ i ∈ Finset.range r, sval A i := by
  have h1 := det_gram A
  rw [Matrix.det_mul, Matrix.det_transpose, Finset.prod_pow, Fin.prod_univ_eq_prod_range (fun i => sval A i) r] at h1
  have h2 : 0 ≤ ∏ i ∈ Finset.range r, sval A i := Finset.prod_nonneg fun i _ => sval_nonneg _ _
  rw [← abs_of_nonneg h2]
  exact abs_eq_abs.2 (mul_self_eq_mul_self_iff.1 (by rw [h1, sq]))

theorem sval_orth_le {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ} (hU : Uᵀ * U = 1) (i : ℕ) :
    sval U i ≤ 1 ∧ sval Uᵀ i ≤ 1 :=
  ⟨(sval_antitone U (Nat.zero_le i)).trans (sval_orth_zero_le hU),
    (sval_antitone Uᵀ (Nat.zero_le i)).trans ((sval_transpose_zero_le U).trans (sval_orth_zero_le hU))⟩

theorem det_compress_le {m n : ℕ} {A : Matrix (Fin m) (Fin r) ℝ} {B : Matrix (Fin n) (Fin r) ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) (G : Matrix (Fin m) (Fin n) ℝ) : |(Aᵀ * G * B).det| ≤ ∏ i ∈ Finset.range r, sval G i := by
  rw [abs_det_eq]
  have n0 : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (i : ℕ), 0 ≤ sval X i := fun X i => sval_nonneg X i
  calc ∏ i ∈ Finset.range r, sval (Aᵀ * G * B) i ≤ ∏ i ∈ Finset.range r, (sval (Aᵀ * G) i * sval B i) := horn _ _ _
    _ ≤ ∏ i ∈ Finset.range r, sval (Aᵀ * G) i := Finset.prod_le_prod₀ (fun i _ => mul_nonneg (n0 _ _) (n0 _ _))
        fun i _ => mul_le_of_le_one_right (n0 _ _) (sval_orth_le hB i).1
    _ ≤ ∏ i ∈ Finset.range r, (sval Aᵀ i * sval G i) := horn _ _ _
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => mul_nonneg (n0 _ _) (n0 _ _))
        fun i _ => mul_le_of_le_one_left (n0 _ _) (sval_orth_le hA i).2

variable {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ}
  {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}

theorem grad_factor (hM : IsCompactSVD M U s V) (W : Layers h) (l : Fin L) :
    grad M W l = ((suf W l.succ)ᵀ * U) * (Matrix.diagonal s * (pre W l.castSucc * V)ᵀ) := by
  rw [grad, hM.2.2.2.2, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem svdK_eq_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : A.rank = svdK A := by
  conv_lhs => rw [← svd_eq A]
  exact rank_dec (svdU_orth A) (svdV_orth A) fun i => (svdK_pos A i.2).ne'

theorem svdK_grad_le (hM : IsCompactSVD M U s V) (W : Layers h) (l : Fin L) : svdK (grad M W l) ≤ r := by
  rw [← svdK_eq_rank, grad_factor hM]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa using Matrix.rank_le_width ((suf W l.succ)ᵀ * U)

theorem det_grad_frame (hM : IsCompactSVD M U s V) (hQ : IsAlignedFrame U V Q) (W : Layers h) (l : Fin L) :
    ((Q l.succ)ᵀ * grad M W l * Q l.castSucc).det = minor Q W l * ∏ i, s i := by
  have h1 : (Q l.succ)ᵀ * grad M W l * Q l.castSucc = ((Q (Fin.last L))ᵀ * suf W l.succ * Q l.succ)ᵀ * Matrix.diagonal s *
      ((Q l.castSucc)ᵀ * pre W l.castSucc * Q 0)ᵀ := by
    rw [grad_factor hM, hQ.2.1, hQ.2.2]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, Matrix.det_diagonal, minor]
  ring

/-- Used in place of the structure of the set `Z` of Section 4: where the gradients are bounded, a bound for
the integral of a negative power of the minor gives one for the same power of the `r`-th singular value of the
gradient. The minor may also vanish outside `Z`. -/
theorem minor_le_sval (hr : 0 < r) (hM : IsCompactSVD M U s V) (hQ : IsAlignedFrame U V Q) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Layers h) (l : Fin L), nF (grad M W l) ≤ R →
      |minor Q W l| ≤ C * sval (grad M W l) (r - 1) := by
  have hs : 0 < ∏ i, s i := Finset.prod_pos fun i _ => hM.2.2.2.1 i
  refine ⟨R ^ (r - 1) / ∏ i, s i, by positivity, fun W l hW => ?_⟩
  have h1 := det_compress_le (hQ.1 l.succ) (hQ.1 l.castSucc) (grad M W l)
  rw [det_grad_frame hM hQ, abs_mul, abs_of_pos hs] at h1
  have h2 : ∏ i ∈ Finset.range r, sval (grad M W l) i ≤ R ^ (r - 1) * sval (grad M W l) (r - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [Finset.prod_range_succ, Nat.add_sub_cancel]
    refine mul_le_mul_of_nonneg_right ?_ (sval_nonneg _ _)
    calc ∏ i ∈ Finset.range k, sval (grad M W l) i ≤ ∏ _i ∈ Finset.range k, R :=
          Finset.prod_le_prod₀ (fun i _ => sval_nonneg _ _) fun i _ => (sval_le_nF _ _).trans hW
      _ = R ^ k := by simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  exact h1.trans h2

theorem svdK_grad_eq (hr : 0 < r) (hM : IsCompactSVD M U s V) {W : Layers h} {l : Fin L}
    (h0 : 0 < sval (grad M W l) (r - 1)) : svdK (grad M W l) = r := by
  refine le_antisymm (svdK_grad_le hM W l) ?_
  by_contra hc
  exact h0.ne' (svdK_zero _ (by omega))

end SchattenPDeepLinearCriticalExponents
