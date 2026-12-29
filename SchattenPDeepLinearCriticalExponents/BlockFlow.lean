/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.BlockChain
public import SchattenPDeepLinearCriticalExponents.DiagRegion

/-!
# Solutions with an added block

The second part of Theorem C4(iv) of the written proof: for `L ≥ 2` and `1 < p < ∞`, solutions of
the early flow that stay in the space of weights with an added orthogonal block. The target `M` acts
on the first block by a `2 × 2` matrix and on the added pair of vectors by a number `σ`. A second
target `M₁` acts on the first block in the same way and on the added pair by `0`. If `σ > 0` and `p >
L`, then for solutions of this form with a given bound for the gradients on `[0, T]`, `T > 0`, the
coefficients of the added block at the time `T` have a positive lower bound that does not depend on
their positive initial values.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {b : (k : Fin (L + 1)) → Matrix (Fin (h k)) (Fin 2) ℝ}
  {z : (k : Fin (L + 1)) → Fin (h k) → ℝ}

/-- The space of all weights of block form. -/
def blockS (b : (k : Fin (L + 1)) → Matrix (Fin (h k)) (Fin 2) ℝ) (z : (k : Fin (L + 1)) → Fin (h k) → ℝ) :
    Submodule ℝ (Layers h) where
  carrier := {W | ∃ C d, W = blockW b z C d}
  add_mem' := by
    rintro _ _ ⟨C, d, rfl⟩ ⟨C', d', rfl⟩
    refine ⟨C + C', d + d', ?_⟩
    funext l
    change blk b z (C l) (d l) l.succ l.castSucc + blk b z (C' l) (d' l) l.succ l.castSucc = blk b z (C l + C' l) (d l + d' l) l.succ l.castSucc
    simp only [blk, Matrix.mul_add, Matrix.add_mul, add_smul]; abel
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    funext l
    change (0 : Matrix _ _ ℝ) = blk b z 0 0 l.succ l.castSucc
    simp [blk]
  smul_mem' := by
    rintro c _ ⟨C, d, rfl⟩
    refine ⟨c • C, c • d, ?_⟩
    funext l
    change c • blk b z (C l) (d l) l.succ l.castSucc = blk b z (c • C l) (c * d l) l.succ l.castSucc
    simp only [blk, smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- The coefficient of the added block in layer `l`. -/
def dco (z : (k : Fin (L + 1)) → Fin (h k) → ℝ) (W : Layers h) (l : Fin L) : ℝ :=
  z l.succ ⬝ᵥ (lay W l *ᵥ z l.castSucc)

theorem coef_blk (hb : IsBlockFrame b z) (K : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (k k' : Fin (L + 1)) :
    z k ⬝ᵥ (blk b z K c k k' *ᵥ z k') = c := by
  rw [blk, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hb.1, Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    hb.2.1, dotProduct_smul]
  simp [hb.2.1]

theorem dco_blockW (hb : IsBlockFrame b z) (C : Fin L → Matrix (Fin 2) (Fin 2) ℝ) (d : Fin L → ℝ) (l : Fin L) :
    dco z (blockW b z C d) l = d l := coef_blk hb _ _ _ _

theorem frob_vec {m n : ℕ} (x x' : Fin m → ℝ) (y y' : Fin n → ℝ) :
    frob (Matrix.vecMulVec x y) (Matrix.vecMulVec x' y') = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  rw [frob_eq_sum, dotProduct, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]; ring

/-- The steepest direction of a layer in block form. -/
theorem two_block_steepest {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {x u : Fin m → ℝ} {y v : Fin n → ℝ} (hx : x ⬝ᵥ x = 1)
    (hu : u ⬝ᵥ u = 1) (hxu : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ y = 1) (hv : v ⬝ᵥ v = 1) (hyv : y ⬝ᵥ v = 0) {g D : ℝ} (hg : 0 ≤ g)
    {G : Matrix (Fin m) (Fin n) ℝ} (hG : G = g • Matrix.vecMulVec x y + D • Matrix.vecMulVec u v) :
    ∃ a : ℝ, 0 ≤ a ∧ schatten p (a • Matrix.vecMulVec x y + ((dnorm p G ^ (1 / ((p : ℝ) - 1)))⁻¹ * ph p D) • Matrix.vecMulVec u v) ≤ 1 ∧
      dnorm p G ≤ frob G (a • Matrix.vecMulVec x y + ((dnorm p G ^ (1 / ((p : ℝ) - 1)))⁻¹ * ph p D) • Matrix.vecMulVec u v) := by
  have hp1 := coe_gt hp
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have o : ∀ {m : ℕ} {x u : Fin m → ℝ}, x ⬝ᵥ x = 1 → u ⬝ᵥ u = 1 → x ⬝ᵥ u = 0 →
      (Matrix.of fun a => ![x a, u a])ᵀ * (Matrix.of fun a => ![x a, u a]) = 1 := by
    intro m x u h1 h2 h3
    have h4 : u ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact h3
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j
    · simpa [dotProduct] using h1
    · simpa [dotProduct] using h3
    · simpa [dotProduct] using h4
    · simpa [dotProduct] using h2
  have e : ∀ c : Fin 2 → ℝ, dec (Matrix.of fun a => ![x a, u a]) c (Matrix.of fun a => ![y a, v a]) =
      c 0 • Matrix.vecMulVec x y + c 1 • Matrix.vecMulVec u v := by
    intro c; ext i j
    rw [dec_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
    simp; ring
  have hU := o hx hu hxu
  have hV := o hy hv hyv
  have hG' : dec (Matrix.of fun a => ![x a, u a]) ![g, D] (Matrix.of fun a => ![y a, v a]) = G := by rw [e, hG]; rfl
  have h1 := dec_steepest hp hU hV ![g, D]
  have h2 : dnorm p G ^ (1 / ((p : ℝ) - 1)) = nrm p ![g, D] := by
    rw [← hG', dnorm_dec_abs hp1 ENNReal.coe_ne_top hU hV, ENNReal.coe_toReal, nrm, ← Real.rpow_mul (by positivity)]
    congr 1
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hG', e] at h1
  refine ⟨(nrm p ![g, D])⁻¹ * ph p g, ?_, ?_⟩
  · rw [ph_of_nonneg hg]
    have : 0 ≤ nrm p ![g, D] := by rw [← h2]; exact Real.rpow_nonneg (dnorm_nonneg _ _) _
    positivity
  · rw [h2]; exact h1

/-- The block form of the early flow. The third of the five statements for each layer is needed for
`first_block_mono`. The last two are the coefficients of the added block in the gradient and in the
steepest direction. -/
theorem block_direction (hL : 2 ≤ L) (hb : IsBlockFrame b z) {p : ℝ≥0} (hp : 1 < p)
    {M M₁ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Λ : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} (hM : Carries b z M Λ σ)
    (hM₁ : Carries b z M₁ Λ 0) {W : Layers h} (hW : W ∈ blockS b z) : ∃ X ∈ blockS b z, ∀ l,
      schatten p (lay X l) ≤ 1 ∧ dnorm p (grad M W l) ≤ frob (grad M W l) (lay X l) ∧
      0 ≤ frob (grad M₁ W l) (lay X l) ∧ z l.succ ⬝ᵥ (grad M W l *ᵥ z l.castSucc) = σ * ∏ j ∈ Finset.univ.erase l, dco z W j ∧
      dco z X l = (dnorm p (grad M W l) ^ (1 / ((p : ℝ) - 1)))⁻¹ * ph p (σ * ∏ j ∈ Finset.univ.erase l, dco z W j) := by
  obtain ⟨C, d, rfl⟩ := hW
  simp only [dco_blockW hb]
  have key : ∀ l : Fin L, ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (e : ℝ),
      schatten p (blk b z K e l.succ l.castSucc) ≤ 1 ∧ dnorm p (grad M (blockW b z C d) l) ≤ frob (grad M (blockW b z C d) l) (blk b z K e l.succ l.castSucc) ∧
      0 ≤ frob (grad M₁ (blockW b z C d) l) (blk b z K e l.succ l.castSucc) ∧
      z l.succ ⬝ᵥ (grad M (blockW b z C d) l *ᵥ z l.castSucc) = σ * ∏ j ∈ Finset.univ.erase l, d j ∧
      e = (dnorm p (grad M (blockW b z C d) l) ^ (1 / ((p : ℝ) - 1)))⁻¹ * ph p (σ * ∏ j ∈ Finset.univ.erase l, d j) := by
    intro l
    obtain ⟨Φ, -, h1⟩ := grad_blk (C := C) (d := d) hL hb l
    have h2 := h1 M Λ σ hM
    have h3 := h1 M₁ Λ 0 hM₁
    obtain ⟨g, α, β, hg, hα, hβ, h4⟩ := block_factor hL hb l (Φ Λ)
    have hperp : ∀ (k : Fin (L + 1)) (α : Fin 2 → ℝ), (b k *ᵥ α) ⬝ᵥ z k = 0 := by
      intro k α
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hb.1, zero_dotProduct]
    have h5 : grad M (blockW b z C d) l = g • Matrix.vecMulVec (b l.succ *ᵥ α) (b l.castSucc *ᵥ β) +
        (σ * ∏ j ∈ Finset.univ.erase l, d j) • Matrix.vecMulVec (z l.succ) (z l.castSucc) := by rw [h2, blk, h4]
    obtain ⟨a, ha, h6, h7⟩ := two_block_steepest hp hα (hb.2.1 _) (hperp _ α) hβ (hb.2.1 _) (hperp _ β) hg h5
    set e := (dnorm p (grad M (blockW b z C d) l) ^ (1 / ((p : ℝ) - 1)))⁻¹ * ph p (σ * ∏ j ∈ Finset.univ.erase l, d j) with he
    have h8 : blk b z (a • Matrix.vecMulVec α β) e l.succ l.castSucc = a • Matrix.vecMulVec (b l.succ *ᵥ α) (b l.castSucc *ᵥ β) +
        e • Matrix.vecMulVec (z l.succ) (z l.castSucc) := by
      rw [blk, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
    refine ⟨a • Matrix.vecMulVec α β, e, ?_, ?_, ?_, ?_, rfl⟩
    · rw [h8]; exact h6
    · rw [h8]; exact h7
    · rw [h3, h8, blk, h4, zero_mul, zero_smul, add_zero, frob_smul_left, frob_add_right, frob_smul_right, frob_smul_right, frob_vec, frob_vec,
        hα, hβ, hperp, zero_mul, mul_zero, add_zero]
      positivity
    · rw [h2, coef_blk hb]
  choose K e h1 h2 h3 h4 h5 using key
  refine ⟨blockW b z K e, ⟨K, e, rfl⟩, fun l => ⟨h1 l, h2 l, h3 l, h4 l, ?_⟩⟩
  rw [dco_blockW hb]; exact h5 l

/-- The solutions with a small added block, of which `exists_rank_two` takes a limit. -/
theorem exists_block_flow (hL : 2 ≤ L) (hb : IsBlockFrame b z) {p : ℝ≥0} (hp : 1 < p)
    {M M₁ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Λ : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} (hM : Carries b z M Λ σ)
    (hM₁ : Carries b z M₁ Λ 0) {w : Layers h} (hw : w ∈ blockS b z) :
    ∃ Y : ℝ → Layers h, GFlow p M 0 Y ∧ Y 0 = w ∧ ∀ t, 0 ≤ t → Y t ∈ blockS b z := by
  refine exists_gflow_mem (coe_gt hp) M 0 (blockS b z) (fun x hx => ?_) hw
  obtain ⟨X, hX, h1⟩ := block_direction hL hb hp hM hM₁ hx
  have e : res M 0 x = M := by simp [res]
  exact ⟨X, hX, fun l => (h1 l).1, by rw [rate, dpot, e]; exact Finset.sum_le_sum fun l _ => (h1 l).2.1⟩

/-- The equations of a solution of block form, as long as the added coefficients are positive. -/
theorem block_velocity (hL : 2 ≤ L) (hb : IsBlockFrame b z) {p : ℝ≥0} (hp : 1 < p)
    {M M₁ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Λ : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} (hσ : 0 < σ) (hM : Carries b z M Λ σ)
    (hM₁ : Carries b z M₁ Λ 0) {Y : ℝ → Layers h} (hY : GFlow p M 0 Y) (hS : ∀ t, 0 ≤ t → Y t ∈ blockS b z) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), (∀ l, 0 < dco z (Y t) l) → ∀ l,
      0 ≤ frob (grad M₁ (Y t) l) (lay (velocity Y t) l) ∧ 0 < dnorm p (grad M (Y t) l) ∧
      HasDerivAt (fun τ => dco z (Y τ) l) ((dnorm p (grad M (Y t) l) ^ (1 / ((p : ℝ) - 1)))⁻¹ *
        (σ * ∏ j ∈ Finset.univ.erase l, dco z (Y t) j) ^ (1 / ((p : ℝ) - 1))) t := by
  have hp1 := coe_gt hp
  filter_upwards [hY.1.ae_hasDerivAt, hY.2, ae_restrict_mem measurableSet_Ici] with t h1 h2 ht hpos l
  obtain ⟨X, -, h3⟩ := block_direction hL hb hp hM hM₁ (hS t ht)
  obtain ⟨h4, h5, h6, h7, h8⟩ := h3 l
  have hD : 0 < σ * ∏ j ∈ Finset.univ.erase l, dco z (Y t) j := mul_pos hσ (Finset.prod_pos fun j _ => hpos j)
  have hG : grad M (Y t) l ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_mulVec, dotProduct_zero] at h7
    exact hD.ne h7
  have e : res M 0 (Y t) = M := by simp [res]
  have h9 := (isSteepest_iff_dnorm hp1 _ _ l _).1 (h2 l)
  rw [e] at h9
  have h10 : lay (velocity Y t) l = lay X l :=
    (eq_sdir hp1 ENNReal.coe_ne_top hG h9.1 h9.2).trans (eq_sdir hp1 ENNReal.coe_ne_top hG h4 h5).symm
  refine ⟨by rw [h10]; exact h6, lt_of_le_of_ne (dnorm_nonneg _ _) fun h0 => hG ?_, ?_⟩
  · exact (dnorm_eq_zero hp1).1 h0.symm
  · have h11 : HasDerivAt (fun τ => dco z (Y τ) l) (z l.succ ⬝ᵥ (lay (velocity Y t) l *ᵥ z l.castSucc)) t := by
      have h12 : HasDerivAt (fun τ => ∑ i, z l.succ i * ∑ j, Y τ l i j * z l.castSucc j)
          (∑ i, z l.succ i * ∑ j, velocity Y t l i j * z l.castSucc j) t :=
        HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ => (h1 l i j).mul_const _).const_mul _
      exact h12
    refine h11.congr_deriv ?_
    rw [h10]
    exact h8.trans (by rw [ph_of_nonneg hD.le])

theorem isAC_dco {Y : ℝ → Layers h} (hY : IsPath Y) (l : Fin L) : IsAC fun t => dco z (Y t) l := by
  have : IsAC fun τ => ∑ i, z l.succ i * ∑ j, Y τ l i j * z l.castSucc j :=
    IsAC.sum _ fun i _ => (IsAC.const _).mul (IsAC.sum _ fun j _ => (hY.entry l i j).mul (IsAC.const _))
  exact this

/-- Keeps the first block of the limit in `exists_rank_two` away from zero. -/
theorem first_block_mono (hL : 2 ≤ L) (hb : IsBlockFrame b z) {p : ℝ≥0} (hp : 1 < p)
    {M M₁ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Λ : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} (hσ : 0 < σ) (hM : Carries b z M Λ σ)
    (hM₁ : Carries b z M₁ Λ 0) {Y : ℝ → Layers h} (hY : GFlow p M 0 Y) (hS : ∀ t, 0 ≤ t → Y t ∈ blockS b z)
    (hpos : ∀ t, 0 < t → ∀ l, 0 < dco z (Y t) l) {t : ℝ} (ht : 0 ≤ t) : frob M₁ (net (Y 0)) ≤ frob M₁ (net (Y t)) := by
  have h1 := (isAC_pot M₁ 0 hY.1).sub_ge le_rfl ht (c := 0) (by
    filter_upwards [hY.1.ae_hasDerivAt, block_velocity hL hb hp hσ hM hM₁ hY hS] with τ h2 h3 hτ
    rw [(hasDerivAt_pot M₁ 0 h2).deriv, dpot]
    have e : res M₁ 0 (Y τ) = M₁ := by simp [res]
    rw [e]
    exact Finset.sum_nonneg fun l _ => (h3 (hpos τ hτ.1) l).1)
  simp only [pot] at h1
  linarith

/-- Keeps the added block of the limit in `exists_rank_two` away from zero. -/
theorem block_lower (hL : 2 ≤ L) (hb : IsBlockFrame b z) {p : ℝ≥0} (hpL : L < p)
    {M M₁ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Λ : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} (hσ : 0 < σ) (hM : Carries b z M Λ σ)
    (hM₁ : Carries b z M₁ Λ 0) {T R : ℝ} (hT : 0 < T) (hR : 0 < R) : ∃ m : ℝ, 0 < m ∧ ∀ Y : ℝ → Layers h, GFlow p M 0 Y →
      (∀ t, 0 ≤ t → Y t ∈ blockS b z) → (∀ l, 0 < dco z (Y 0) l) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ l, dnorm p (grad M (Y t) l) ≤ R) → ∀ l, m ≤ dco z (Y T) l := by
  have hpL' : (L : ℝ) < p := by exact_mod_cast hpL
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hp : 1 < p := by
    rw [← NNReal.coe_lt_coe]; push_cast; linarith
  set α : ℝ := (L - 1) / (p - 1) with hα
  have hα0 : 0 < α := div_pos (by linarith) hp1
  have hα1 : α < 1 := (div_lt_one hp1).2 (by linarith)
  set γ : ℝ := 1 / (1 - α) with hγ
  have hγ1 : 1 ≤ γ := by rw [hγ, le_div_iff₀ (by linarith)]; linarith
  have hγ0 : 0 < γ := by linarith
  have hγα : γ - 1 = γ * α := by
    have : 1 - α ≠ 0 := by linarith
    rw [hγ]; field_simp; ring
  set c : ℝ := (R ^ (1 / ((p : ℝ) - 1)))⁻¹ * σ ^ (1 / ((p : ℝ) - 1)) with hc
  have hc0 : 0 < c := by positivity
  set φ : ℝ → ℝ := fun t => (c / γ * t) ^ γ with hφ
  have hcγ : 0 < c / γ := by positivity
  have hφd : ∀ t, HasDerivAt φ (γ * (c / γ * t) ^ (γ - 1) * (c / γ)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => c / γ * t) (c / γ) t := by simpa using (hasDerivAt_id t).const_mul (c / γ)
    refine (h1.rpow_const (p := γ) (Or.inr hγ1)).congr_deriv ?_
    ring
  have hφac : IsAC φ := by
    intro T hT
    have h1 : ContDiff ℝ 1 φ := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hφd t).differentiableAt, ?_⟩
      have h2 : deriv φ = fun t => γ * (c / γ * t) ^ (γ - 1) * (c / γ) := funext fun t => (hφd t).deriv
      rw [h2]
      exact (continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun t => Or.inr (by linarith))).mul continuous_const
    exact h1.contDiffOn.absolutelyContinuousOnInterval
  refine ⟨φ T, by positivity, fun Y hY hS h0 hbd => ?_⟩
  have hφpos : ∀ t, 0 < t → 0 < φ t := fun t ht => by positivity
  have hφ0 : φ 0 = 0 := by simp [hφ, hγ0.ne']
  have main := bootstrap (φ := fun (l : Fin L) t => φ (min t T) - dco z (Y (min t T)) l) (fun l => by
      have h1 : ContinuousOn (fun t => φ t - dco z (Y t) l) (Ici 0) := (IsAC.continuousOn_Ici hφac).sub (isAC_dco hY.1 l).continuousOn_Ici
      exact h1.comp (by fun_prop) fun t ht => mem_Ici.2 (le_min ht hT.le)) (by
    intro t ht hh l
    set t' := min t T with ht'
    have ht'0 : 0 ≤ t' := le_min ht hT.le
    have ht'T : t' ≤ T := min_le_right _ _
    have hh' : ∀ τ, 0 ≤ τ → τ < t' → ∀ j, φ τ ≤ dco z (Y τ) j := by
      intro τ h1 h2 j
      have h3 := hh τ ⟨h1, h2.trans_le (min_le_left _ _)⟩ j
      have h4 : min τ T = τ := min_eq_left (h2.le.trans ht'T)
      simp only [h4] at h3; linarith
    have hac : IsAC fun τ => dco z (Y τ) l + -φ τ := (isAC_dco hY.1 l).add hφac.neg
    have h5 := hac.sub_ge le_rfl ht'0 (c := 0) (by
      filter_upwards [block_velocity hL hb hp hσ hM hM₁ hY hS] with τ h6 hτ
      have h7 := hh' τ hτ.1.le hτ.2
      have hφτ := hφpos τ hτ.1
      obtain ⟨-, h8, h9⟩ := h6 (fun j => hφτ.trans_le (h7 j)) l
      have h10 := h9.add (hφd τ).neg
      have h11 : deriv (fun τ => dco z (Y τ) l + -φ τ) τ = _ := h10.deriv
      rw [h11]
      have hcard : (Finset.univ.erase l).card = L - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
      have h12 : φ τ ^ (L - 1) ≤ ∏ j ∈ Finset.univ.erase l, dco z (Y τ) j := by
        rw [← hcard, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => hφτ.le) fun j _ => h7 j
      have hq : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
      have h13 : (R ^ (1 / ((p : ℝ) - 1)))⁻¹ * (σ * φ τ ^ (L - 1)) ^ (1 / ((p : ℝ) - 1)) ≤
          (dnorm p (grad M (Y τ) l) ^ (1 / ((p : ℝ) - 1)))⁻¹ * (σ * ∏ j ∈ Finset.univ.erase l, dco z (Y τ) j) ^ (1 / ((p : ℝ) - 1)) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact inv_anti₀ (Real.rpow_pos_of_pos h8 _) (Real.rpow_le_rpow h8.le (hbd τ hτ.1.le (hτ.2.le.trans ht'T) l) hq)
        · exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h12 hσ.le) hq
      have h14 : γ * (c / γ * τ) ^ (γ - 1) * (c / γ) = (R ^ (1 / ((p : ℝ) - 1)))⁻¹ * (σ * φ τ ^ (L - 1)) ^ (1 / ((p : ℝ) - 1)) := by
        have h15 : 0 ≤ c / γ * τ := mul_nonneg hcγ.le hτ.1.le
        rw [Real.mul_rpow hσ.le (by positivity), ← mul_assoc, ← hc, ← Real.rpow_natCast, ← Real.rpow_mul hφτ.le, hφ, ← Real.rpow_mul h15]
        have h16 : γ * (((L - 1 : ℕ) : ℝ) * (1 / ((p : ℝ) - 1))) = γ - 1 := by
          rw [hγα, Nat.cast_sub (by omega), hα]; push_cast; ring
        rw [h16]; field_simp
      linarith)
    have h17 := h0 l
    simp only [hφ0] at h5
    linarith)
  intro l
  have := main T hT.le l
  simp only [min_self] at this
  linarith

end

end SchattenPDeepLinearCriticalExponents
