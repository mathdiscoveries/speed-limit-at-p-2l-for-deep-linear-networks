/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.GapEstimates
public import SchattenPDeepLinearCriticalExponents.Unstable

/-!
# States of lower rank

The limit states of rank below `r` of the early flow of a two-layer network, in the coordinates `A =
W₂ᵀ U` and `B = W₁ V`, and the estimates for matrices near them: the gap in the singular values, the
projectors, and their commutation with `diag(s)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {m r : ℕ}

/-- A state `c` of lower rank: `‖c‖_F ≤ R` and `c = q diag(σ) yᵀ`, where `q` and `y` have `k` orthonormal
columns, `0 < k < r`, the columns of `y` are eigenvectors of `diag(s)` with eigenvalues `d_i`, and `σ_i
d_i ≥ 2 μ`. So the singular values of `c diag(s)` are zero or at least `2 μ`. The elements `(c, c)` of
the sets `K'` of Section 5 give such states, in the coordinates `W₂ᵀ U` and `W₁ V`. -/
def LowState (s : Fin r → ℝ) (μ R : ℝ) (c : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  nF c ≤ R ∧ ∃ (k : ℕ) (_ : 0 < k ∧ k < r) (q : Matrix (Fin m) (Fin k) ℝ) (y : Matrix (Fin r) (Fin k) ℝ) (σ d : Fin k → ℝ),
    qᵀ * q = 1 ∧ yᵀ * y = 1 ∧ (∀ i, 2 * μ ≤ σ i * d i) ∧ Matrix.diagonal s * y = y * Matrix.diagonal d ∧ c = dec q σ y

theorem low_mul {k : ℕ} {q : Matrix (Fin m) (Fin k) ℝ} {y : Matrix (Fin r) (Fin k) ℝ} {σ d : Fin k → ℝ} {s : Fin r → ℝ}
    (h : Matrix.diagonal s * y = y * Matrix.diagonal d) :
    dec q σ y * Matrix.diagonal s = dec q (fun i => σ i * d i) y := by
  have h1 : yᵀ * Matrix.diagonal s = Matrix.diagonal d * yᵀ := by
    have := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul, Matrix.diagonal_transpose] using this
  rw [dec, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_assoc q, Matrix.diagonal_mul_diagonal, dec]

theorem dec_ones {k : ℕ} (q : Matrix (Fin m) (Fin k) ℝ) (y : Matrix (Fin r) (Fin k) ℝ) :
    dec q (fun _ => 1) y = q * yᵀ := by
  rw [dec, Matrix.diagonal_one, Matrix.mul_one]

/-- What is used about the states of lower rank. -/
theorem LowState.facts {s : Fin r → ℝ} {μ R : ℝ} (hμ : 0 < μ) {c : Matrix (Fin m) (Fin r) ℝ} (hc : LowState s μ R c) :
    (∀ i, sval (c * Matrix.diagonal s) i = 0 ∨ 2 * μ ≤ sval (c * Matrix.diagonal s) i) ∧
    2 * μ ≤ nF (c * Matrix.diagonal s) ∧
    Lp μ (c * Matrix.diagonal s) * c = 0 ∧ c * Rp μ (c * Matrix.diagonal s) = 0 ∧
    Matrix.diagonal s * Rp μ (c * Matrix.diagonal s) = Rp μ (c * Matrix.diagonal s) * Matrix.diagonal s := by
  obtain ⟨-, k, hk, q, y, σ, d, hq, hy, hσ, hd, rfl⟩ := hc
  rw [low_mul hd]
  set γ : Fin k → ℝ := fun i => σ i * d i with hγ
  have hγ0 : ∀ i, 0 ≤ γ i := fun i => by have := hσ i; simp only [hγ]; linarith
  have hH : cutH μ (dec q γ y) = q * yᵀ := by
    rw [cutH, sfun_dec hq hy hγ0 (cut_low hμ (by positivity)), ← dec_ones]
    congr 1
    funext i
    exact cut_high hμ (by have := hσ i; simp only [hγ]; linarith)
  have hL : Lp μ (dec q γ y) = 1 - q * qᵀ := by
    rw [Lp, hH, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, hy, Matrix.one_mul]
  have hR : Rp μ (dec q γ y) = 1 - y * yᵀ := by
    rw [Rp, hH, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc qᵀ, hq, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the singular values
    set f : ℝ → ℝ := fun x => if 0 < x ∧ x < 2 * μ then 1 else 0 with hf
    have h1 := sum_sval_dec hq hy hγ0 f (by simp [hf])
    have h2 : ∑ i, f (γ i) = 0 := Finset.sum_eq_zero fun i _ => by
      simp only [hf]; rw [ite_eq_right]; exact fun h => absurd h.2 (not_lt.2 (hσ i))
    rw [h2, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by simp only [hf]; split_ifs <;> norm_num] at h1
    intro i
    rcases lt_or_ge i r with hi | hi
    · have h3 := h1 ⟨i, hi⟩ (Finset.mem_univ _)
      by_contra hcon
      push Not at hcon
      simp only [hf] at h3
      rw [ite_eq_left ⟨lt_of_le_of_ne (sval_nonneg _ _) (Ne.symm hcon.1), hcon.2⟩] at h3
      exact one_ne_zero h3
    · exact Or.inl (sval_of_le _ hi)
  · have h1 : (γ ⟨0, hk.1⟩) ^ 2 ≤ frob (dec q γ y) (dec q γ y) := by
      rw [frob_dec_same hq hy]
      have := Finset.single_le_sum (f := fun i => γ i * γ i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ ⟨0, hk.1⟩)
      rw [sq]; exact this
    exact (hσ ⟨0, hk.1⟩).trans (Real.le_sqrt_of_sq_le h1)
  · rw [hL, dec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc q qᵀ, ← Matrix.mul_assoc qᵀ, ← Matrix.mul_assoc qᵀ, hq,
      Matrix.one_mul, ← Matrix.mul_assoc, sub_self]
  · rw [hR, dec, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc _ yᵀ, ← Matrix.mul_assoc yᵀ, hy, Matrix.one_mul, sub_self]
  · have h1 : yᵀ * Matrix.diagonal s = Matrix.diagonal d * yᵀ := by
      have := congrArg Matrix.transpose hd
      simpa [Matrix.transpose_mul, Matrix.diagonal_transpose] using this
    rw [hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, hd, Matrix.mul_assoc y yᵀ, h1,
      Matrix.mul_assoc]

/-- A direction in the range of `P_c`. -/
theorem LowState.exists_direction {s : Fin r → ℝ} {μ R : ℝ} (hμ : 0 < μ) (hrm : r ≤ m) {c : Matrix (Fin m) (Fin r) ℝ}
    (hc : LowState s μ R c) : ∃ z : Matrix (Fin m) (Fin r) ℝ, z ≠ 0 ∧ Pp μ (c * Matrix.diagonal s) z = z := by
  obtain ⟨-, k, hk, q, y, σ, d, hq, hy, hσ, hd, rfl⟩ := hc
  rw [low_mul hd]
  have hγ0 : ∀ i, 0 ≤ σ i * d i := fun i => by have := hσ i; linarith
  have hH : cutH μ (dec q (fun i => σ i * d i) y) = q * yᵀ := by
    rw [cutH, sfun_dec hq hy hγ0 (cut_low hμ (by positivity)), ← dec_ones]
    congr 1
    funext i
    exact cut_high hμ (by have := hσ i; linarith)
  obtain ⟨u, hu, hqu⟩ := exists_unit_perp q (hk.2.trans_le hrm)
  obtain ⟨v, hv, hyv⟩ := exists_unit_perp y hk.2
  refine ⟨Matrix.vecMulVec u v, fun h0 => ?_, ?_⟩
  · have h1 : u ⬝ᵥ (Matrix.vecMulVec u v *ᵥ v) = 1 := by
      rw [Matrix.vecMulVec_mulVec, hv]; simpa using hu
    rw [h0] at h1
    simp at h1
  · have h1 : (cutH μ (dec q (fun i => σ i * d i) y))ᵀ * Matrix.vecMulVec u v = 0 := by
      rw [hH, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_vecMulVec, hqu]
      ext i j; simp [Matrix.mul_apply]
    have h2 : Matrix.vecMulVec u v * (cutH μ (dec q (fun i => σ i * d i) y))ᵀ = 0 := by
      have h3 : v ᵥ* y = 0 := by rw [← Matrix.mulVec_transpose]; exact hyv
      rw [hH, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.vecMulVec_mul, h3]
      ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [Pp, Lp, Rp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_zero, sub_zero, Matrix.mul_sub,
      Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.zero_mul, sub_zero]

section near

variable {s : Fin r → ℝ} {μ R s₁ : ℝ} (hμ : 0 < μ) (hs₁ : ∀ i, |s i| ≤ s₁) (hs₁0 : 0 ≤ s₁)
include hμ hs₁ hs₁0

theorem LowState.near_gapped {c b : Matrix (Fin m) (Fin r) ℝ} (hc : LowState s μ R c) {ε₀ ε : ℝ} (hb : nF (b - c) ≤ ε₀)
    (hε : s₁ * ε₀ ≤ ε) (hεμ : ε ≤ μ) : Gapped ε μ (b * Matrix.diagonal s) ∧ μ ≤ nF (b * Matrix.diagonal s) := by
  have h1 : nF (b * Matrix.diagonal s - c * Matrix.diagonal s) ≤ ε := by
    rw [← Matrix.sub_mul]
    exact (nF_mul_diag _ hs₁).trans ((mul_le_mul_of_nonneg_left hb hs₁0).trans hε)
  have h2 := hc.facts hμ
  constructor
  · intro i
    have h3 := (weyl (b * Matrix.diagonal s) (c * Matrix.diagonal s) i).trans h1
    rw [abs_le] at h3
    rcases h2.1 i with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have h3 := nF_sub (b * Matrix.diagonal s) (b * Matrix.diagonal s - c * Matrix.diagonal s)
    rw [sub_sub_cancel] at h3
    linarith [h2.2.1]

/-- The projectors of the two layers almost commute with `diag(s)`. -/
theorem LowState.commute {c : Matrix (Fin m) (Fin r) ℝ} (hc : LowState s μ R c) {ε₀ : ℝ} {a b : Matrix (Fin m) (Fin r) ℝ}
    (ha : nF (a - c) ≤ ε₀) (hb : nF (b - c) ≤ ε₀) (β : Matrix (Fin m) (Fin r) ℝ) :
    nF (Pp μ (a * Matrix.diagonal s) β * Matrix.diagonal s) ≤ nF (Pp μ (b * Matrix.diagonal s) (β * Matrix.diagonal s)) +
      4 * projB m r * projK r μ * s₁ ^ 2 * ε₀ * nF β := by
  have hB := (projB_pos m r).le
  have hK := projK_nonneg r hμ
  have hcomm := (hc.facts hμ).2.2.2.2
  set D := Matrix.diagonal s with hD
  have hd : ∀ {k : ℕ} (z : Matrix (Fin k) (Fin r) ℝ), nF (z * D) ≤ s₁ * nF z := fun z => nF_mul_diag z hs₁
  have hd' : ∀ {k : ℕ} (z : Matrix (Fin r) (Fin k) ℝ), nF (D * z) ≤ s₁ * nF z := fun z => by
    rw [← nF_transpose, Matrix.transpose_mul, hD, Matrix.diagonal_transpose, ← nF_transpose z]
    exact nF_mul_diag _ hs₁
  have ea : nF (a * D - c * D) ≤ s₁ * ε₀ := by
    rw [← Matrix.sub_mul]; exact (hd _).trans (mul_le_mul_of_nonneg_left ha hs₁0)
  have eb : nF (b * D - c * D) ≤ s₁ * ε₀ := by
    rw [← Matrix.sub_mul]; exact (hd _).trans (mul_le_mul_of_nonneg_left hb hs₁0)
  have hε : 0 ≤ ε₀ := (nF_nonneg _).trans ha
  have eab : nF (a * D - b * D) ≤ 2 * (s₁ * ε₀) := by
    have := nF_add (a * D - c * D) (c * D - b * D)
    rw [sub_add_sub_cancel, nF_sub_comm (c * D)] at this
    linarith
  have key : Pp μ (a * D) β * D = Pp μ (b * D) (β * D) + ((Lp μ (a * D) - Lp μ (b * D)) * β * (Rp μ (a * D) * D) +
      Lp μ (b * D) * β * ((Rp μ (a * D) - Rp μ (c * D)) * D + D * (Rp μ (c * D) - Rp μ (b * D)))) := by
    simp only [Pp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, hcomm, Matrix.mul_assoc]
    abel
  have n1 : nF ((Lp μ (a * D) - Lp μ (b * D)) * β * (Rp μ (a * D) * D)) ≤ projK r μ * (2 * (s₁ * ε₀)) * nF β * (s₁ * projB m r) := by
    refine (nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (nF_nonneg _))) ?_ (nF_nonneg _) ?_)
    · exact (Lp_lipschitz hμ _ _).trans (mul_le_mul_of_nonneg_left eab hK)
    · exact (hd _).trans (mul_le_mul_of_nonneg_left (nF_Rp _ _) hs₁0)
    · have := nF_nonneg β; positivity
  have n2 : nF ((Rp μ (a * D) - Rp μ (c * D)) * D + D * (Rp μ (c * D) - Rp μ (b * D))) ≤ 2 * (s₁ * (projK r μ * (s₁ * ε₀))) := by
    refine (nF_add _ _).trans ?_
    have q1 := (hd (Rp μ (a * D) - Rp μ (c * D))).trans (mul_le_mul_of_nonneg_left
      ((Rp_lipschitz hμ _ _).trans (mul_le_mul_of_nonneg_left ea hK)) hs₁0)
    have q2 := (hd' (Rp μ (c * D) - Rp μ (b * D))).trans (mul_le_mul_of_nonneg_left
      ((Rp_lipschitz hμ _ _).trans (mul_le_mul_of_nonneg_left ((nF_sub_comm _ _).le.trans eb) hK)) hs₁0)
    linarith
  have n3 : nF (Lp μ (b * D) * β * ((Rp μ (a * D) - Rp μ (c * D)) * D + D * (Rp μ (c * D) - Rp μ (b * D)))) ≤
      projB m r * nF β * (2 * (s₁ * (projK r μ * (s₁ * ε₀)))) :=
    (nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans (mul_le_mul_of_nonneg_right (nF_Lp _ _) (nF_nonneg _))) n2 (nF_nonneg _)
      (mul_nonneg hB (nF_nonneg _)))
  rw [key]
  refine (nF_add _ _).trans (add_le_add le_rfl ((nF_add _ _).trans ((add_le_add n1 n3).trans (le_of_eq ?_))))
  ring

/-- The projector at `b` is small on a trapped state `a'`, up to the square of the distance of the two solutions. This is
the estimate before the last paragraph of the proof of Lemma 7. -/
theorem LowState.proj_state {c' : Matrix (Fin m) (Fin r) ℝ} (hc' : LowState s μ R c') {ε₀ : ℝ} (hR : 0 ≤ R)
    {a' b' : Matrix (Fin m) (Fin r) ℝ} (ha' : nF (a' - c') ≤ ε₀) (hb' : nF (b' - c') ≤ ε₀)
    (y : Matrix (Fin m) (Fin r) ℝ) : nF (Pp μ y a') ≤ projB m r ^ 2 * ε₀ +
      projK r μ ^ 2 * R * (nF (y - b' * Matrix.diagonal s) + s₁ * ε₀) ^ 2 := by
  have hK := projK_nonneg r hμ
  obtain ⟨-, -, f1, f2, -⟩ := hc'.facts hμ
  set D := Matrix.diagonal s with hD
  have hy : nF (y - c' * D) ≤ nF (y - b' * D) + s₁ * ε₀ := by
    have h1 := nF_add (y - b' * D) (b' * D - c' * D)
    rw [sub_add_sub_cancel, ← Matrix.sub_mul] at h1
    exact h1.trans (add_le_add le_rfl ((nF_mul_diag _ hs₁).trans (mul_le_mul_of_nonneg_left hb' hs₁0)))
  have h1 : Pp μ y a' = Pp μ y (a' - c') + (Lp μ y - Lp μ (c' * D)) * c' * (Rp μ y - Rp μ (c' * D)) := by
    rw [Pp_sub, Matrix.sub_mul _ _ c', f1, sub_zero, Matrix.mul_sub, Matrix.mul_assoc _ c' (Rp μ (c' * D)), f2, Matrix.mul_zero,
      sub_zero]
    simp only [Pp]; abel
  set Z := nF (y - b' * D) + s₁ * ε₀ with hZ
  have hZ0 : 0 ≤ Z := (nF_nonneg _).trans hy
  rw [h1]
  refine (nF_add _ _).trans (add_le_add ((nF_Pp _ _ _).trans (mul_le_mul_of_nonneg_left ha' (by positivity))) ?_)
  have l1 := (Lp_lipschitz hμ y (c' * D)).trans (mul_le_mul_of_nonneg_left hy hK)
  have l2 := (Rp_lipschitz hμ y (c' * D)).trans (mul_le_mul_of_nonneg_left hy hK)
  calc _ ≤ projK r μ * Z * R * (projK r μ * Z) :=
        (nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans (mul_le_mul l1 hc'.1 (nF_nonneg _) (by positivity))) l2 (nF_nonneg _)
          (by positivity))
    _ = _ := by ring

end near

end SchattenPDeepLinearCriticalExponents
