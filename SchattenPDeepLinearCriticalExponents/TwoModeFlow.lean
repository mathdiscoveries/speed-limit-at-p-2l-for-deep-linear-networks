/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.TwoModeChain
public import SchattenPDeepLinearCriticalExponents.TwoModeScalar

/-!
# The rank-one family solves the early flow

The first part of Theorem C4(iv) of the written proof, for `L ≥ 2` and `1 < p < ∞`: the curve of
weights of rank one with positive coefficients that solve the scalar equations is a solution of the
early flow, and its product has rank one.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

section
variable {u u' : Fin (h (Fin.last L)) → ℝ} {v v' : Fin (h 0) → ℝ} {e : (k : Fin (L + 1)) → Fin (h k) → ℝ}

theorem twoModeVector_zero (hL : 0 < L) (ξ η : ℝ) : twoModeVector u u' v v' e ξ η 0 = ξ • v + η • v' := by
  have h0 : (0 : Fin (L + 1)) ≠ Fin.last L := fun h1 => by simp [Fin.ext_iff] at h1; omega
  rw [twoModeVector, Function.update_of_ne h0, Function.update_self]

theorem twoModeVector_last (ξ η : ℝ) : twoModeVector u u' v v' e ξ η (Fin.last L) = ξ • u + η • u' := by
  rw [twoModeVector, Function.update_self]

theorem twoModeVector_mid {k : Fin (L + 1)} (h0 : k ≠ 0) (h1 : k ≠ Fin.last L) (ξ η : ℝ) :
    twoModeVector u u' v v' e ξ η k = e k := by
  rw [twoModeVector, Function.update_of_ne h1, Function.update_of_ne h0]

theorem twoModeLayers_eq_chain (ξ η β : ℝ) : twoModeLayers u u' v v' e ξ η β =
    chain (twoModeVector u u' v v' e ξ η) fun l => if l.castSucc = 0 ∨ l.succ = Fin.last L then 1 else β := rfl

/-- The family is linear in its three coefficients. -/
theorem twoModeLayers_linear (hL : 2 ≤ L) (ξ η β : ℝ) : twoModeLayers u u' v v' e ξ η β =
    ξ • twoModeLayers u u' v v' e 1 0 0 + η • twoModeLayers u u' v v' e 0 1 0 + β • twoModeLayers u u' v v' e 0 0 1 := by
  have hL0 : 0 < L := by omega
  have key0 : ∀ k : Fin (L + 1), k = 0 → ∀ (ξ η : ℝ) j, twoModeVector u u' v v' e ξ η k j =
      ξ * twoModeVector u u' v v' e 1 0 k j + η * twoModeVector u u' v v' e 0 1 k j ∧ twoModeVector u u' v v' e 0 0 k j = 0 := by
    rintro _ rfl ξ η j
    simp only [twoModeVector_zero hL0]; simp
  have key1 : ∀ k : Fin (L + 1), k = Fin.last L → ∀ (ξ η : ℝ) j, twoModeVector u u' v v' e ξ η k j =
      ξ * twoModeVector u u' v v' e 1 0 k j + η * twoModeVector u u' v v' e 0 1 k j ∧ twoModeVector u u' v v' e 0 0 k j = 0 := by
    rintro _ rfl ξ η j
    simp only [twoModeVector_last]; simp
  have keym : ∀ k : Fin (L + 1), k ≠ 0 → k ≠ Fin.last L → ∀ (ξ η : ℝ), twoModeVector u u' v v' e ξ η k = e k := fun k h0 h1 ξ η =>
    twoModeVector_mid h0 h1 ξ η
  funext l i j
  change _ = ξ * twoModeLayers u u' v v' e 1 0 0 l i j + η * twoModeLayers u u' v v' e 0 1 0 l i j + β * twoModeLayers u u' v v' e 0 0 1 l i j
  simp only [twoModeLayers]
  by_cases h0 : l.castSucc = 0
  · have h1 : l.succ ≠ Fin.last L := fun h1 => by simp [Fin.ext_iff] at h0 h1; omega
    have h2 : l.succ ≠ 0 := Fin.succ_ne_zero l
    simp only [h0, true_or, ite_true, one_mul, keym _ h2 h1]
    rw [(key0 _ h0 ξ η j).1, (key0 _ h0 0 0 j).2]; ring
  · by_cases h1 : l.succ = Fin.last L
    · have h2 : l.castSucc ≠ Fin.last L := (Fin.castSucc_lt_last l).ne
      simp only [h1, or_true, ite_true, one_mul, keym _ h0 h2]
      rw [(key1 _ h1 ξ η i).1, (key1 _ h1 0 0 i).2]; ring
    · have h2 : l.castSucc ≠ Fin.last L := (Fin.castSucc_lt_last l).ne
      have h3 : l.succ ≠ 0 := Fin.succ_ne_zero l
      simp only [h0, h1, or_self, ite_false, keym _ h0 h2, keym _ h3 h1]; ring

end

/-- Orthonormality of two columns of an orthonormal frame. -/
theorem col_dot {r m : ℕ} {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (i j : Fin r) :
    (fun a => U a i) ⬝ᵥ (fun a => U a j) = if i = j then 1 else 0 := by
  have := congrFun (congrFun hU i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

theorem svd_mulVec {m n r : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) (i : Fin r) :
    M *ᵥ (fun a => V a i) = s i • (fun a => U a i) ∧ Mᵀ *ᵥ (fun a => U a i) = s i • (fun a => V a i) := by
  obtain ⟨hU, hV, -, -, rfl⟩ := hM
  have h1 : U * Matrix.diagonal s * Vᵀ * V = U * Matrix.diagonal s := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have h2 : (U * Matrix.diagonal s * Vᵀ)ᵀ * U = V * Matrix.diagonal s := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
      Matrix.mul_assoc, hU, Matrix.mul_one]
  constructor
  · ext a
    have := congrFun (congrFun h1 a) i
    rw [Matrix.mul_diagonal] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← this]; rfl
  · ext a
    have := congrFun (congrFun h2 a) i
    rw [Matrix.mul_diagonal] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← this]; rfl

/-- The first part of Theorem C4(iv): the curve with the coefficients of `two_mode_scalar` solves the early flow. -/
theorem two_mode_flow (hL : 2 ≤ L) {r : ℕ} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ} (hM : IsCompactSVD M U s V)
    {i₁ i₂ : Fin r} (h12 : i₁ ≠ i₂) {p : ℝ≥0} (hp : 1 < p) {e : (k : Fin (L + 1)) → Fin (h k) → ℝ}
    (he : ∀ k, k ≠ 0 → k ≠ Fin.last L → e k ⬝ᵥ e k = 1) {ξ η β : ℝ → ℝ}
    (hpos : ∀ t, 0 ≤ t → 0 < ξ t ∧ 0 < η t ∧ 0 < β t)
    (hξ : ∀ t, 0 ≤ t → HasDerivAt ξ ((√((s i₂ * ξ t) ^ 2 + (s i₁ * η t) ^ 2))⁻¹ * (s i₂ * ξ t)) t)
    (hη : ∀ t, 0 ≤ t → HasDerivAt η ((√((s i₂ * ξ t) ^ 2 + (s i₁ * η t) ^ 2))⁻¹ * (s i₁ * η t)) t)
    (hβ : ∀ t, 0 ≤ t → HasDerivAt β 1 t) {form : ℝ → ℝ → ℝ → Layers h}
    (hform : form = twoModeLayers (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e) :
    EarlyFlow p M (fun t => form (ξ t) (η t) (β t)) ∧ ∀ t, 0 ≤ t → (net (form (ξ t) (η t) (β t))).rank = 1 := by
  have hL0 : 0 < L := by omega
  have hp1 := coe_gt hp
  have hs := hM.2.2.2.1
  set y : ℝ → (k : Fin (L + 1)) → Fin (h k) → ℝ := fun t => twoModeVector (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e (ξ t) (η t) with hy
  set c : ℝ → Fin L → ℝ := fun t l => if l.castSucc = 0 ∨ l.succ = Fin.last L then 1 else β t with hc
  have hW : ∀ t, form (ξ t) (η t) (β t) = chain (y t) (c t) := fun t => by rw [hform]; rfl
  have hcpos : ∀ t, 0 ≤ t → ∀ l, 0 < c t l := fun t ht l => by
    simp only [hc]; split_ifs
    · exact one_pos
    · exact (hpos t ht).2.2
  have hyu : ∀ t k, k ≠ 0 → k ≠ Fin.last L → y t k ⬝ᵥ y t k = 1 := fun t k h0 h1 => by
    simp only [hy, twoModeVector_mid h0 h1]; exact he k h0 h1
  have hM1 : ∀ x z : ℝ, M *ᵥ (x • (fun a => V a i₂) + z • fun a => V a i₁) = (s i₂ * x) • (fun a => U a i₂) + (s i₁ * z) • fun a => U a i₁ := by
    intro x z
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, (svd_mulVec hM i₂).1, (svd_mulVec hM i₁).1, smul_smul, smul_smul,
      mul_comm x, mul_comm z]
  have hM2 : ∀ x z : ℝ, Mᵀ *ᵥ (x • (fun a => U a i₂) + z • fun a => U a i₁) = (s i₂ * x) • (fun a => V a i₂) + (s i₁ * z) • fun a => V a i₁ := by
    intro x z
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, (svd_mulVec hM i₂).2, (svd_mulVec hM i₁).2, smul_smul, smul_smul,
      mul_comm x, mul_comm z]
  have hdot : ∀ {m : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}, Uᵀ * U = 1 → ∀ x z x' z' : ℝ,
      (x • (fun a => U a i₂) + z • fun a => U a i₁) ⬝ᵥ (x' • (fun a => U a i₂) + z' • fun a => U a i₁) = x * x' + z * z' := by
    intro m U hU x z x' z'
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, col_dot hU, h12, h12.symm, ite_true, ite_false, smul_eq_mul]
    ring
  constructor
  swap
  · intro t ht
    rw [hW]
    obtain ⟨C, hC, h1⟩ := net_chain hL0 (hyu t) (hcpos t ht)
    obtain ⟨p1, p2, -⟩ := hpos t ht
    have e1 : (0 : ℝ) < ξ t * ξ t + η t * η t := by positivity
    have h2 : y t (Fin.last L) ⬝ᵥ y t (Fin.last L) = ξ t * ξ t + η t * η t := by simp only [hy, twoModeVector_last]; exact hdot hM.1 _ _ _ _
    have h3 : y t 0 ⬝ᵥ y t 0 = ξ t * ξ t + η t * η t := by simp only [hy, twoModeVector_zero hL0]; exact hdot hM.2.1 _ _ _ _
    have h4 : (net (chain (y t) (c t))).rank ≤ 1 := by
      rw [h1, ← Matrix.smul_vecMulVec]; exact Matrix.rank_vecMulVec_le _ _
    have h5 : (net (chain (y t) (c t))).rank ≠ 0 := by
      intro h6
      have h8 : net (chain (y t) (c t)) *ᵥ y t 0 = 0 := by
        have h9 : net (chain (y t) (c t)) *ᵥ y t 0 ∈ LinearMap.range (net (chain (y t) (c t))).mulVecLin := ⟨_, rfl⟩
        rw [Matrix.rank, Submodule.finrank_eq_zero] at h6
        rwa [h6, Submodule.mem_bot] at h9
      have h7 := congrArg (fun A => y t (Fin.last L) ⬝ᵥ A *ᵥ y t 0) h1
      simp only [h8] at h7
      simp only [dotProduct_zero, Matrix.smul_mulVec, dotProduct_smul, Matrix.vecMulVec_mulVec] at h7
      simp only [op_smul_eq_smul, smul_eq_mul, h2, h3] at h7
      have h10 := mul_pos hC (mul_pos e1 e1)
      linarith
    omega
  have hd : ∀ t, 0 ≤ t → ∀ l i j, HasDerivAt (fun t => form (ξ t) (η t) (β t) l i j)
      (form ((√((s i₂ * ξ t) ^ 2 + (s i₁ * η t) ^ 2))⁻¹ * (s i₂ * ξ t)) ((√((s i₂ * ξ t) ^ 2 + (s i₁ * η t) ^ 2))⁻¹ * (s i₁ * η t)) 1 l i j) t := by
    intro t ht l i j
    rw [hform]
    have h1 : ∀ x z b : ℝ, twoModeLayers (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e x z b l i j =
        x * twoModeLayers (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e 1 0 0 l i j +
        z * twoModeLayers (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e 0 1 0 l i j +
        b * twoModeLayers (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e 0 0 1 l i j := fun x z b => by
      conv_lhs => rw [twoModeLayers_linear hL]
      rfl
    rw [h1]
    simp only [h1 (ξ _)]
    exact (((hξ t ht).mul_const _).add ((hη t ht).mul_const _)).add ((hβ t ht).mul_const _)
  have hbound : ∀ x z : ℝ, |(√(x ^ 2 + z ^ 2))⁻¹ * x| ≤ 1 ∧ |(√(x ^ 2 + z ^ 2))⁻¹ * z| ≤ 1 := by
    intro x z
    have h1 : |x| ≤ √(x ^ 2 + z ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg z])
    have h2 : |z| ≤ √(x ^ 2 + z ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg x])
    constructor <;> rw [abs_mul, abs_of_nonneg (by positivity), ← div_eq_inv_mul]
    · exact div_le_one_of_le₀ h1 (by positivity)
    · exact div_le_one_of_le₀ h2 (by positivity)
  rw [earlyFlow_iff_gflow]
  refine ⟨?_, ?_⟩
  · intro T hT
    have hlip : ∀ {f f' : ℝ → ℝ}, (∀ t, 0 ≤ t → HasDerivAt f (f' t) t) → (∀ t, 0 ≤ t → |f' t| ≤ 1) →
        ∀ x ∈ uIcc 0 T, ∀ z ∈ uIcc 0 T, |f x - f z| ≤ |x - z| := by
      intro f f' h1 h2 x hx z hz
      rw [uIcc_of_le hT] at hx hz
      have := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := 1)
        (fun t ht => (h1 t ht.1).hasDerivWithinAt) (fun t ht => h2 t ht.1) hz hx
      simpa using this
    set A := twoModeLayers (h := h) (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e 1 0 0
    set B := twoModeLayers (h := h) (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e 0 1 0
    set D := twoModeLayers (h := h) (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e 0 0 1
    have hl : LipschitzOnWith (‖A‖₊ + ‖B‖₊ + ‖D‖₊) (fun t => form (ξ t) (η t) (β t)) (uIcc 0 T) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_
      have e1 : form (ξ x) (η x) (β x) - form (ξ z) (η z) (β z) = (ξ x - ξ z) • A + (η x - η z) • B + (β x - β z) • D := by
        rw [hform, twoModeLayers_linear hL (ξ x), twoModeLayers_linear hL (ξ z)]
        simp only [sub_smul]; abel
      have b1 := hlip hξ (fun t _ => (hbound _ _).1) x hx z hz
      have b2 := hlip hη (fun t _ => (hbound _ _).2) x hx z hz
      have b3 := hlip hβ (fun t _ => by simp) x hx z hz
      rw [dist_eq_norm, e1, Real.dist_eq]
      calc _ ≤ ‖(ξ x - ξ z) • A‖ + ‖(η x - η z) • B‖ + ‖(β x - β z) • D‖ := norm_add₃_le
        _ = |ξ x - ξ z| * ‖A‖ + |η x - η z| * ‖B‖ + |β x - β z| * ‖D‖ := by simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ |x - z| * ‖A‖ + |x - z| * ‖B‖ + |x - z| * ‖D‖ := by gcongr
        _ = _ := by push_cast; ring
    exact hl.absolutelyContinuousOnInterval
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    replace ht : 0 ≤ t := ht
    obtain ⟨p1, p2, p3⟩ := hpos t ht
    set ρ := √((s i₂ * ξ t) ^ 2 + (s i₁ * η t) ^ 2) with hρdef
    have hq1 : 0 < s i₂ * ξ t := mul_pos (hs _) p1
    have hq2 : 0 < s i₁ * η t := mul_pos (hs _) p2
    have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
    have hρ2 : ρ * ρ = (s i₂ * ξ t) ^ 2 + (s i₁ * η t) ^ 2 := Real.mul_self_sqrt (by positivity)
    have hvel : velocity (fun t => form (ξ t) (η t) (β t)) t = form (ρ⁻¹ * (s i₂ * ξ t)) (ρ⁻¹ * (s i₁ * η t)) 1 := by
      funext l i j; exact (hd t ht l i j).deriv
    rw [hvel]
    intro l
    rw [isSteepest_iff_dnorm hp1]
    set y' := twoModeVector (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e (ρ⁻¹ * (s i₂ * ξ t)) (ρ⁻¹ * (s i₁ * η t)) with hy'
    have hunit : ρ⁻¹ * (s i₂ * ξ t) * (ρ⁻¹ * (s i₂ * ξ t)) + ρ⁻¹ * (s i₁ * η t) * (ρ⁻¹ * (s i₁ * η t)) = 1 := by
      have : ρ⁻¹ * (s i₂ * ξ t) * (ρ⁻¹ * (s i₂ * ξ t)) + ρ⁻¹ * (s i₁ * η t) * (ρ⁻¹ * (s i₁ * η t)) = (ρ⁻¹ * ρ⁻¹) * (ρ * ρ) := by rw [hρ2]; ring
      rw [this]; field_simp
    have hu : ∀ k, y' k ⬝ᵥ y' k = 1 := by
      intro k
      by_cases h0 : k = 0
      · subst h0
        rw [hy', twoModeVector_zero hL0, hdot hM.2.1]; exact hunit
      by_cases h1 : k = Fin.last L
      · subst h1
        rw [hy', twoModeVector_last, hdot hM.1]; exact hunit
      · rw [hy', twoModeVector_mid h0 h1]; exact he k h0 h1
    have hX : (Matrix.of (form (ρ⁻¹ * (s i₂ * ξ t)) (ρ⁻¹ * (s i₁ * η t)) 1 l) : Matrix _ _ ℝ) = Matrix.vecMulVec (y' l.succ) (y' l.castSucc) := by
      have h1 : form (ρ⁻¹ * (s i₂ * ξ t)) (ρ⁻¹ * (s i₁ * η t)) 1 = chain y' (fun _ => 1) := by
        rw [hform, twoModeLayers_eq_chain]; congr 1; funext l; split_ifs <;> rfl
      rw [h1]
      have := lay_chain (y := y') (c := fun _ => 1) l
      rw [one_smul] at this; exact this
    have hinv : ∀ x : ℝ, ρ * (ρ⁻¹ * x) = x := fun x => by field_simp
    obtain ⟨C, hC, hG⟩ := grad_chain hL (hyu t) (hcpos t ht) (M := M) hρ (y' := y') (by
        rw [hy', twoModeVector_zero hL0]; simp only [hy, twoModeVector_last]
        rw [hM2, smul_add, smul_smul, smul_smul, hinv, hinv]) (by
        rw [hy', twoModeVector_last]; simp only [hy, twoModeVector_zero hL0]
        rw [hM1, smul_add, smul_smul, smul_smul, hinv, hinv]) (fun k h0 h1 => by
        rw [hy', twoModeVector_mid h0 h1]; simp only [hy, twoModeVector_mid h0 h1]) (by
        simp only [hy, twoModeVector_last, twoModeVector_zero hL0]
        rw [hM1, hdot hM.1]
        positivity) l
    have h2 : grad (res M 0 (form (ξ t) (η t) (β t))) (form (ξ t) (η t) (β t)) l = C • Matrix.vecMulVec (y' l.succ) (y' l.castSucc) := by
      rw [← hG, hW]
      congr 1
      simp [res]
    rw [hX, h2]
    exact rankOne_steepest hp (hu _) (hu _) hC.le

end

end SchattenPDeepLinearCriticalExponents
