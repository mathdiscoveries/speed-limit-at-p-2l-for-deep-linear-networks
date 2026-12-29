/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.TwoLayer
public import SchattenPDeepLinearCriticalExponents.LowState
public import SchattenPDeepLinearCriticalExponents.AlignMax

/-!
# Critical weights that are not maximisers

For `1 < p < ∞` and `p > L`, members of `K` that use all `r` singular directions of the target are
maximisers; for a target of rank one all members of `K` are. For `L = 2` and `p > 2` the other
members give states of lower rank for the reduced flow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

/-- The case of full rank in Lemma 4 for `p > L`. -/
theorem align_of_full (hL : 0 < L) {p : ℝ≥0} (hpL : L < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {f : ℝ} (hf : 0 < f) {σ : Fin k → ℝ} (hσ : ∀ i, 0 < σ i) (hσ1 : ∑ i, σ i ^ (p : ℝ) = 1)
    {e : Fin k ↪ Fin r} (he : ∀ i, s (e i) = f * σ i ^ ((p : ℝ) - L)) (hk : k = r) : f = jmax L p M := by
  have hpL' : (L : ℝ) < p := by exact_mod_cast hpL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have ha : 0 < (p : ℝ) - L := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  subst hk
  have hb : Function.Bijective e := Finite.injective_iff_bijective.1 e.injective
  rw [jmax, ite_eq_left hpL, hM.alignMax_eq, ← (Equiv.ofBijective e hb).sum_comp]
  have h1 : ∀ i, s (Equiv.ofBijective e hb i) ^ ((p : ℝ) / (p - L)) = f ^ ((p : ℝ) / (p - L)) * σ i ^ (p : ℝ) := fun i => by
    rw [Equiv.ofBijective_apply, he, Real.mul_rpow hf.le (Real.rpow_nonneg (hσ i).le _), ← Real.rpow_mul (hσ i).le]
    congr 2
    field_simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, hσ1, mul_one, ← Real.rpow_mul hf.le]
  have h2 : (p : ℝ) / (p - L) * ((p - L) / p) = 1 := by field_simp
  rw [h2, Real.rpow_one]

/-- The case of rank one in Theorem C3. -/
theorem align_eq_of_rank_one (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (hpL : L < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin 1) ℝ} {s : Fin 1 → ℝ} {V : Matrix (Fin (h 0)) (Fin 1) ℝ}
    (hM : IsCompactSVD M U s V) {W : Layers h} (hW : W ∈ criticalSet p M) : align p M W = jmax L p M := by
  obtain ⟨k, σ, Q, hk, hσ, hσ1, hWe, hQ⟩ := critical_diag hL hp hW
  have hf : 0 < frob M (net W) := ((mem_criticalSet_iff hL (coe_gt hp)).1 hW).1
  obtain ⟨e, he⟩ := frame_index hM (fun i => mul_pos hf (Real.rpow_pos_of_pos (hσ i) _)) hQ
  have h1 : k ≤ 1 := by simpa using Fintype.card_le_of_embedding e
  rw [criticalSet_align hL (coe_gt hp) hW]
  exact align_of_full hL hpL hM hf hσ hσ1 he (by omega)

variable {h : Fin (2 + 1) → ℕ}

/-- The other members of `K` in the coordinates of Section 5. -/
theorem critical_low {p : ℝ≥0} (hp : 2 < p) {M : Matrix (Fin (h (Fin.last 2))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last 2))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {s₀ : ℝ} (hs₀ : 0 < s₀) (hs : ∀ i, s₀ ≤ s i) :
    ∃ μ > (0 : ℝ), ∃ R : ℝ, 0 ≤ R ∧ ∀ W ∈ criticalSet p M, align p M W < jmax 2 p M →
      LowState s μ R (redA U W) ∧ redA U W = redB V W := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  have hpr : (2 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp1)).ne'
  set J := |jmax 2 p M| + 1 with hJ
  have hJ0 : 0 < J := by positivity
  set q := (s₀ / J) ^ (1 / ((p : ℝ) - 2)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨q * s₀ / 2, by positivity, √r * layF h * layBound h, mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (layF_nonneg h))
    (layBound_nonneg h), fun W hW hlt => ?_⟩
  obtain ⟨k, σ, Q, hk, hσ, hσ1, hWe, hQ⟩ := critical_diag two_pos hp1 hW
  have hf : 0 < frob M (net W) := ((mem_criticalSet_iff two_pos (coe_gt hp1)).1 hW).1
  rw [criticalSet_align two_pos (coe_gt hp1) hW] at hlt
  generalize frob M (net W) = f at hf hlt hQ
  set d : Fin k → ℝ := fun i => f * σ i ^ ((p : ℝ) - ((2 : ℕ) : ℝ)) with hd
  have hd0 : ∀ i, 0 < d i := fun i => mul_pos hf (Real.rpow_pos_of_pos (hσ i) _)
  obtain ⟨e, he⟩ := frame_index hM hd0 hQ
  have hkr : k < r := by
    refine lt_of_le_of_ne (by simpa using Fintype.card_le_of_embedding e) fun hk' => ?_
    exact hlt.ne (align_of_full (h := h) two_pos (by exact_mod_cast hp) hM hf hσ hσ1 he hk')
  obtain ⟨hU, hV, -, hs0, hMe⟩ := hM
  have hQ0 := hQ.1 0
  have hQ2 := hQ.1 (Fin.last 2)
  have hQM := hQ.2.1
  have hQM' := hQ.2.2
  set D := Matrix.diagonal s with hD
  set y := Uᵀ * Q (Fin.last 2) with hy
  set y' := Vᵀ * Q 0 with hy'
  have e1 : D * y' = y * Matrix.diagonal d := by
    have h1 := congrArg (fun Z => Uᵀ * Z) hQM
    simp only [hMe] at h1
    rw [hy, hy', Matrix.mul_assoc, ← h1]
    simp only [← Matrix.mul_assoc]
    rw [hU, Matrix.one_mul]
  have e2 : D * y = y' * Matrix.diagonal d := by
    have h1 := congrArg (fun Z => Vᵀ * Z) hQM'
    simp only [hMe, Matrix.transpose_mul, Matrix.transpose_transpose] at h1
    rw [hy, hy', Matrix.mul_assoc, ← h1, hD, Matrix.diagonal_transpose]
    simp only [← Matrix.mul_assoc]
    rw [hV, Matrix.one_mul]
  have hyy : y = y' := by
    ext i j
    have h1 := congrFun (congrFun e1 i) j
    have h2 := congrFun (congrFun e2 i) j
    rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1 h2
    have h3 : (s i + d j) * (y i j - y' i j) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith [hs0 i, hd0 j]
    · linarith
  have hyo : yᵀ * y = 1 := by
    have h1 : Q (Fin.last 2) = U * (D * y') * Matrix.diagonal (fun i => (d i)⁻¹) := by
      have h2 := congrArg (fun Z => Z * Matrix.diagonal (fun i => (d i)⁻¹)) hQM
      rw [Matrix.mul_assoc (Q _), diag_mul_inv hd0, Matrix.mul_one] at h2
      rw [← h2, hMe, hy']
      simp only [Matrix.mul_assoc]
    have h3 : U * y = Q (Fin.last 2) := by
      rw [hy]
      conv_lhs => rw [h1]
      conv_rhs => rw [h1]
      rw [Matrix.mul_assoc U (D * y'), ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    have h4 : yᵀ * y = (U * y)ᵀ * (U * y) := by
      rw [Matrix.transpose_mul U y, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    rw [h4, h3, hQ2]
  have hA : redA U W = dec (Q 1) σ y := by
    have h1 : (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from lay W 1) = dec (Q (Fin.last 2)) σ (Q 1) := by
      rw [hWe]; rfl
    rw [redA, h1, dec_transpose]
    simp only [dec, hy, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hB : redB V W = dec (Q 1) σ y' := by
    have h1 : (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from lay W 0) = dec (Q 1) σ (Q 0) := by
      rw [hWe]; rfl
    rw [redB, h1]
    simp only [dec, hy', Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  refine ⟨⟨?_, k, ⟨hk, hkr⟩, Q 1, y, σ, d, hQ.1 1, hyo, fun i => ?_, by rw [e2, hyy], hA⟩, by rw [hA, hB, hyy]⟩
  · refine (redA_le hU W).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.sqrt_nonneg _) (layF_nonneg h)))
    have h1 := norm_le_of_schatten hp0 zero_le_one fun l => (criticalSet_schatten two_pos (coe_gt hp1) hW l).le
    rwa [mul_one] at h1
  · have h1 : s₀ ≤ d i := by rw [← he i]; exact hs _
    have h2 : f ≤ J := by rw [hJ]; linarith [le_abs_self (jmax 2 p M)]
    have h3 : s₀ / J ≤ σ i ^ ((p : ℝ) - 2) := by
      rw [div_le_iff₀ hJ0]
      have h4 : d i = f * σ i ^ ((p : ℝ) - 2) := by simp only [hd]; norm_num
      rw [h4] at h1
      nlinarith [Real.rpow_nonneg (hσ i).le ((p : ℝ) - 2)]
    have h5 : q ≤ σ i := by
      have h6 := Real.rpow_le_rpow (by positivity) h3 (one_div_nonneg.2 (sub_nonneg.2 hpr.le))
      rwa [← Real.rpow_mul (hσ i).le, mul_one_div_cancel (by linarith), Real.rpow_one] at h6
    have h7 := mul_le_mul h5 h1 hs₀.le (hσ i).le
    linarith

/-- Used to translate starts in Section 5.3. -/
theorem exists_lift {M : Matrix (Fin (h (Fin.last 2))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last 2))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (z : Matrix (Fin (h 1)) (Fin r) ℝ) :
    ∃ ζ : Layers h, redA U ζ = z ∧ redB V ζ = z := by
  refine ⟨Fin.cons (α := fun l : Fin 2 => Fin (h l.succ) → Fin (h l.castSucc) → ℝ)
    (show Matrix (Fin (h 1)) (Fin (h 0)) ℝ from z * Vᵀ)
    (Fin.cons (α := fun l : Fin 1 => Fin (h l.succ.succ) → Fin (h l.succ.castSucc) → ℝ)
      (show Matrix (Fin (h (Fin.last 2))) (Fin (h 1)) ℝ from U * zᵀ) finZeroElim), ?_, ?_⟩
  · change (U * zᵀ)ᵀ * U = z
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hM.1, Matrix.mul_one]
  · change z * Vᵀ * V = z
    rw [Matrix.mul_assoc, hM.2.1, Matrix.mul_one]

end SchattenPDeepLinearCriticalExponents
