/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.SdirLocal
public import SchattenPDeepLinearCriticalExponents.BlockGrad
public import SchattenPDeepLinearCriticalExponents.Frames

/-!
# Projectors across a gap

For a matrix whose singular values avoid the interval `(μ/2, μ)`, the projectors on the singular
vectors below the gap, their bounds and Lipschitz constants, and their action on spectral functions.
They are defined by a cutoff function, so they are defined, bounded and Lipschitz on all matrices,
and they are projectors for matrices with the gap.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {m n : ℕ}

/-- A cutoff function for `μ > 0`: `0` up to `μ / 2`, `1` from `μ` on, linear between them. -/
def cut (μ x : ℝ) : ℝ := min 1 (max 0 (2 * x / μ - 1))

theorem cut_nonneg (μ x : ℝ) : 0 ≤ cut μ x := (cut_bounds _).1

theorem cut_le_one (μ x : ℝ) : cut μ x ≤ 1 := (cut_bounds _).2

theorem cut_low {μ x : ℝ} (hμ : 0 < μ) (hx : x ≤ μ / 2) : cut μ x = 0 := by
  have h1 : 2 * x / μ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hμ]; linarith
  rw [cut, max_eq_left h1, min_eq_right zero_le_one]

theorem cut_high {μ x : ℝ} (hμ : 0 < μ) (hx : μ ≤ x) : cut μ x = 1 := by
  have h1 : 1 ≤ 2 * x / μ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hμ]; linarith
  rw [cut, max_eq_right (by linarith), min_eq_left h1]

theorem cut_lipschitz {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) : |cut μ a - cut μ b| ≤ 2 / μ * |a - b| := by
  have h1 : |cut μ a - cut μ b| ≤ |(2 * a / μ - 1) - (2 * b / μ - 1)| := by
    unfold cut
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    exact max_le (abs_nonneg _) le_rfl
  refine h1.trans (le_of_eq ?_)
  have h2 : (2 * a / μ - 1) - (2 * b / μ - 1) = 2 / μ * (a - b) := by ring
  rw [h2, abs_mul, abs_of_pos (by positivity)]

theorem bigPart_eq (e μ a : ℝ) : bigPart e μ a = a ^ e * cut μ a := rfl

theorem smallPart_eq (e μ a : ℝ) : smallPart e μ a = a ^ e * (1 - cut μ a) := by
  rw [smallPart, bigPart_eq]; ring

/-- The singular values of `y` avoid the interval `(e, μ)`. -/
def Gapped (e μ : ℝ) (y : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i, sval y i ≤ e ∨ μ ≤ sval y i

theorem Gapped.mono {e e' μ : ℝ} {y : Matrix (Fin m) (Fin n) ℝ} (hy : Gapped e μ y) (he : e ≤ e') : Gapped e' μ y :=
  fun i => (hy i).imp_left fun h => h.trans he

theorem Gapped.cut {μ : ℝ} (hμ : 0 < μ) {y : Matrix (Fin m) (Fin n) ℝ} (hy : Gapped (μ / 2) μ y) (i : ℕ) :
    cut μ (sval y i) = 0 ∨ cut μ (sval y i) = 1 :=
  (hy i).imp (cut_low hμ) (cut_high hμ)

/-- The partial isometry of the singular vectors above the cutoff. -/
def cutH (μ : ℝ) (y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := sfun (cut μ) y

/-- The projector `P_l` of Section 5.1 on the left singular vectors below the cutoff. -/
def Lp (μ : ℝ) (y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ := 1 - cutH μ y * (cutH μ y)ᵀ

/-- The projector `P_r` of Section 5.1 on the right singular vectors below the cutoff. -/
def Rp (μ : ℝ) (y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 - (cutH μ y)ᵀ * cutH μ y

/-- The operator `z ↦ P_l z P_r`, which replaces `P_c` of Section 5. -/
def Pp (μ : ℝ) (y z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := Lp μ y * z * Rp μ y

theorem Pp_sub (μ : ℝ) (y z w : Matrix (Fin m) (Fin n) ℝ) : Pp μ y (z - w) = Pp μ y z - Pp μ y w := by
  simp only [Pp, Matrix.mul_sub, Matrix.sub_mul]

theorem Pp_add (μ : ℝ) (y z w : Matrix (Fin m) (Fin n) ℝ) : Pp μ y (z + w) = Pp μ y z + Pp μ y w := by
  simp only [Pp, Matrix.mul_add, Matrix.add_mul]

theorem Pp_smul (μ : ℝ) (y : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (z : Matrix (Fin m) (Fin n) ℝ) :
    Pp μ y (c • z) = c • Pp μ y z := by
  simp only [Pp, Matrix.mul_smul, Matrix.smul_mul]

theorem sfun_congr {f g : ℝ → ℝ} {y : Matrix (Fin m) (Fin n) ℝ} (h : ∀ i, f (sval y i) = g (sval y i)) :
    sfun f y = sfun g y := by
  unfold sfun
  congr 1
  funext i
  exact h i

theorem sfun_eq_zero {f : ℝ → ℝ} {y : Matrix (Fin m) (Fin n) ℝ} (h : ∀ i, f (sval y i) = 0) : sfun f y = 0 := by
  unfold sfun
  have : (fun i : Fin (svdK y) => f (sval y i)) = 0 := funext fun i => h i
  rw [this, dec, Matrix.diagonal_zero', Matrix.mul_zero, Matrix.zero_mul]

theorem Lp_sfun (μ : ℝ) (f : ℝ → ℝ) (y : Matrix (Fin m) (Fin n) ℝ) :
    Lp μ y * sfun f y = sfun (fun x => (1 - cut μ x * cut μ x) * f x) y := by
  have h1 : cutH μ y * (cutH μ y)ᵀ * sfun f y = sfun (fun x => cut μ x * cut μ x * f x) y := by
    unfold cutH sfun
    rw [dec_mul_transpose (svdV_orth y), dec_mul_dec (svdU_orth y)]
  rw [Lp, Matrix.sub_mul, Matrix.one_mul, h1]
  unfold sfun
  rw [sub_eq_iff_eq_add, ← dec_add]
  congr 1
  funext i
  ring

theorem sfun_Rp (μ : ℝ) (f : ℝ → ℝ) (y : Matrix (Fin m) (Fin n) ℝ) :
    sfun f y * Rp μ y = sfun (fun x => (1 - cut μ x * cut μ x) * f x) y := by
  have h1 : sfun f y * ((cutH μ y)ᵀ * cutH μ y) = sfun (fun x => cut μ x * cut μ x * f x) y := by
    unfold cutH sfun
    rw [dec_transpose, dec_mul_dec (svdU_orth y), dec_mul_dec (svdV_orth y)]
    congr 1
    funext i
    ring
  rw [Rp, Matrix.mul_sub, Matrix.mul_one, h1]
  unfold sfun
  rw [sub_eq_iff_eq_add, ← dec_add]
  congr 1
  funext i
  ring

section gap

variable {μ : ℝ} (hμ : 0 < μ) {y : Matrix (Fin m) (Fin n) ℝ} (hy : Gapped (μ / 2) μ y)
include hμ hy

theorem Lp_big (e : ℝ) : Lp μ y * sfun (bigPart e μ) y = 0 := by
  rw [Lp_sfun]
  refine sfun_eq_zero fun i => ?_
  rw [bigPart_eq]
  rcases hy.cut hμ i with h | h <;> rw [h] <;> ring

theorem big_Rp (e : ℝ) : sfun (bigPart e μ) y * Rp μ y = 0 := by
  rw [sfun_Rp]
  refine sfun_eq_zero fun i => ?_
  rw [bigPart_eq]
  rcases hy.cut hμ i with h | h <;> rw [h] <;> ring

theorem Pp_small (e : ℝ) : Pp μ y (sfun (smallPart e μ) y) = sfun (smallPart e μ) y := by
  have h1 : ∀ i, (fun x => (1 - cut μ x * cut μ x) * smallPart e μ x) (sval y i) = smallPart e μ (sval y i) := fun i => by
    simp only [smallPart_eq]
    rcases hy.cut hμ i with h | h <;> rw [h] <;> ring
  rw [Pp, Lp_sfun, sfun_congr h1, sfun_Rp, sfun_congr h1]

end gap

theorem nF_sfun_le {f : ℝ → ℝ} {y : Matrix (Fin m) (Fin n) ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |f (sval y i)| ≤ C) :
    nF (sfun f y) ≤ √n * C := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  unfold sfun
  rw [frob_dec_same (svdU_orth y) (svdV_orth y), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin (svdK y), f (sval y i) * f (sval y i) ≤ ∑ _i : Fin (svdK y), C ^ 2 :=
        Finset.sum_le_sum fun i _ => by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = svdK y * C ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast svdK_le y) (sq_nonneg C)

theorem nF_one (m : ℕ) : nF (1 : Matrix (Fin m) (Fin m) ℝ) = √m := nF_orth (by simp)

theorem nF_cutH (μ : ℝ) (y : Matrix (Fin m) (Fin n) ℝ) : nF (cutH μ y) ≤ √n := by
  have := nF_sfun_le (f := cut μ) (y := y) zero_le_one fun i => by
    rw [abs_of_nonneg (cut_nonneg _ _)]; exact cut_le_one _ _
  rw [mul_one] at this
  exact this

/-- A bound for the norms of the projectors. -/
def projB (m n : ℕ) : ℝ := √m + √n + √n * √n + 1

theorem projB_pos (m n : ℕ) : 0 < projB m n := by unfold projB; positivity

theorem nF_Lp (μ : ℝ) (y : Matrix (Fin m) (Fin n) ℝ) : nF (Lp μ y) ≤ projB m n := by
  have h1 := nF_cutH μ y
  have h2 : nF (cutH μ y * (cutH μ y)ᵀ) ≤ √n * √n := (nF_mul _ _).trans (by
    rw [nF_transpose]; exact mul_le_mul h1 h1 (nF_nonneg _) (Real.sqrt_nonneg _))
  have h3 := nF_sub (1 : Matrix (Fin m) (Fin m) ℝ) (cutH μ y * (cutH μ y)ᵀ)
  rw [nF_one] at h3
  have := Real.sqrt_nonneg (n : ℝ)
  unfold projB Lp
  linarith

theorem nF_Rp (μ : ℝ) (y : Matrix (Fin m) (Fin n) ℝ) : nF (Rp μ y) ≤ projB m n := by
  have h1 := nF_cutH μ y
  have h2 : nF ((cutH μ y)ᵀ * cutH μ y) ≤ √n * √n := (nF_mul _ _).trans (by
    rw [nF_transpose]; exact mul_le_mul h1 h1 (nF_nonneg _) (Real.sqrt_nonneg _))
  have h3 := nF_sub (1 : Matrix (Fin n) (Fin n) ℝ) ((cutH μ y)ᵀ * cutH μ y)
  rw [nF_one] at h3
  have := Real.sqrt_nonneg (m : ℝ)
  unfold projB Rp
  linarith

/-- A Lipschitz constant of the projectors, for `μ > 0`. -/
def projK (n : ℕ) (μ : ℝ) : ℝ := 2 * √n * (2 / μ)

theorem projK_nonneg (n : ℕ) {μ : ℝ} (hμ : 0 < μ) : 0 ≤ projK n μ := by unfold projK; positivity

theorem cutH_lipschitz {μ : ℝ} (hμ : 0 < μ) (y z : Matrix (Fin m) (Fin n) ℝ) :
    nF (cutH μ y - cutH μ z) ≤ 2 / μ * nF (y - z) :=
  sfun_lipschitz (cut_low hμ (by positivity)) (by positivity) (fun a b _ _ => cut_lipschitz hμ a b) y z

theorem Lp_lipschitz {μ : ℝ} (hμ : 0 < μ) (y z : Matrix (Fin m) (Fin n) ℝ) :
    nF (Lp μ y - Lp μ z) ≤ projK n μ * nF (y - z) := by
  have h1 : Lp μ y - Lp μ z = cutH μ z * (cutH μ z - cutH μ y)ᵀ + (cutH μ z - cutH μ y) * (cutH μ y)ᵀ := by
    simp only [Lp, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
  have h2 := cutH_lipschitz hμ z y
  rw [nF_sub_comm z y] at h2
  rw [h1]
  calc _ ≤ √n * (2 / μ * nF (y - z)) + 2 / μ * nF (y - z) * √n := by
        refine (nF_add _ _).trans (add_le_add ((nF_mul _ _).trans ?_) ((nF_mul _ _).trans ?_))
        · rw [nF_transpose]; exact mul_le_mul (nF_cutH _ _) h2 (nF_nonneg _) (Real.sqrt_nonneg _)
        · rw [nF_transpose]
          exact mul_le_mul h2 (nF_cutH _ _) (nF_nonneg _) (mul_nonneg (by positivity) (nF_nonneg _))
    _ = _ := by unfold projK; ring

theorem Rp_lipschitz {μ : ℝ} (hμ : 0 < μ) (y z : Matrix (Fin m) (Fin n) ℝ) :
    nF (Rp μ y - Rp μ z) ≤ projK n μ * nF (y - z) := by
  have h1 : Rp μ y - Rp μ z = (cutH μ z)ᵀ * (cutH μ z - cutH μ y) + (cutH μ z - cutH μ y)ᵀ * cutH μ y := by
    simp only [Rp, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
  have h2 := cutH_lipschitz hμ z y
  rw [nF_sub_comm z y] at h2
  rw [h1]
  calc _ ≤ √n * (2 / μ * nF (y - z)) + 2 / μ * nF (y - z) * √n := by
        refine (nF_add _ _).trans (add_le_add ((nF_mul _ _).trans ?_) ((nF_mul _ _).trans ?_))
        · rw [nF_transpose]; exact mul_le_mul (nF_cutH _ _) h2 (nF_nonneg _) (Real.sqrt_nonneg _)
        · rw [nF_transpose]
          exact mul_le_mul h2 (nF_cutH _ _) (nF_nonneg _) (mul_nonneg (by positivity) (nF_nonneg _))
    _ = _ := by unfold projK; ring

theorem nF_Pp (μ : ℝ) (y z : Matrix (Fin m) (Fin n) ℝ) : nF (Pp μ y z) ≤ projB m n ^ 2 * nF z := by
  have h0 := (projB_pos m n).le
  calc _ ≤ nF (Lp μ y * z) * nF (Rp μ y) := nF_mul _ _
    _ ≤ (nF (Lp μ y) * nF z) * nF (Rp μ y) := mul_le_mul_of_nonneg_right (nF_mul _ _) (nF_nonneg _)
    _ ≤ (projB m n * nF z) * projB m n := mul_le_mul (mul_le_mul_of_nonneg_right (nF_Lp _ _) (nF_nonneg _)) (nF_Rp _ _)
        (nF_nonneg _) (mul_nonneg h0 (nF_nonneg _))
    _ = _ := by ring

theorem Pp_lipschitz {μ : ℝ} (hμ : 0 < μ) (y y' z : Matrix (Fin m) (Fin n) ℝ) :
    nF (Pp μ y z - Pp μ y' z) ≤ 2 * projB m n * projK n μ * nF (y - y') * nF z := by
  have h0 := (projB_pos m n).le
  have hK := projK_nonneg n hμ
  have h1 : Pp μ y z - Pp μ y' z = (Lp μ y - Lp μ y') * z * Rp μ y + Lp μ y' * z * (Rp μ y - Rp μ y') := by
    simp only [Pp, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hD : 0 ≤ projK n μ * nF (y - y') := mul_nonneg hK (nF_nonneg _)
  rw [h1]
  calc _ ≤ (projK n μ * nF (y - y')) * nF z * projB m n + projB m n * nF z * (projK n μ * nF (y - y')) := by
        refine (nF_add _ _).trans (add_le_add ((nF_mul _ _).trans ?_) ((nF_mul _ _).trans ?_))
        · exact mul_le_mul ((nF_mul _ _).trans (mul_le_mul_of_nonneg_right (Lp_lipschitz hμ _ _) (nF_nonneg _)))
            (nF_Rp _ _) (nF_nonneg _) (mul_nonneg hD (nF_nonneg _))
        · exact mul_le_mul ((nF_mul _ _).trans (mul_le_mul_of_nonneg_right (nF_Lp _ _) (nF_nonneg _)))
            (Rp_lipschitz hμ _ _) (nF_nonneg _) (mul_nonneg h0 (nF_nonneg _))
    _ = _ := by ring

/-- This replaces the remark that `P_c` vanishes on the tangent space of `K'` at `c`. -/
theorem Pp_big_le {μ : ℝ} (hμ : 0 < μ) {y y' : Matrix (Fin m) (Fin n) ℝ} (hy' : Gapped (μ / 2) μ y') (e : ℝ) :
    nF (Pp μ y (sfun (bigPart e μ) y')) ≤ projK n μ ^ 2 * nF (sfun (bigPart e μ) y') * nF (y - y') ^ 2 := by
  have hK := projK_nonneg n hμ
  have h1 : Pp μ y (sfun (bigPart e μ) y') = (Lp μ y - Lp μ y') * sfun (bigPart e μ) y' * (Rp μ y - Rp μ y') := by
    rw [Pp, Matrix.sub_mul, Lp_big hμ hy', sub_zero, Matrix.mul_sub, Matrix.mul_assoc _ _ (Rp μ y'), big_Rp hμ hy',
      Matrix.mul_zero, sub_zero]
  have hD : 0 ≤ projK n μ * nF (y - y') := mul_nonneg hK (nF_nonneg _)
  rw [h1]
  calc _ ≤ (projK n μ * nF (y - y')) * nF (sfun (bigPart e μ) y') * (projK n μ * nF (y - y')) :=
        (nF_mul _ _).trans (mul_le_mul ((nF_mul _ _).trans (mul_le_mul_of_nonneg_right (Lp_lipschitz hμ _ _) (nF_nonneg _)))
          (Rp_lipschitz hμ _ _) (nF_nonneg _) (mul_nonneg hD (nF_nonneg _)))
    _ = _ := by ring

end SchattenPDeepLinearCriticalExponents
