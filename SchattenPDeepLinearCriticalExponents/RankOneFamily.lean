/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.RankTwo
public import SchattenPDeepLinearCriticalExponents.TwoModeFlow

/-!
# The rank-one family

Theorem C4(iv) of the written proof, for `L ≥ 2`, `1 < p < ∞` and `s_1 > s_2`: from every start of
the family with positive coefficients some solution of the early flow keeps the rank-one form. For
`p > L`, rank `r ≥ 3` and widths at least `r`, another solution from the same start has a product of
rank two at every positive time.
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

/-- The second part of Theorem C4(iv). -/
theorem second_solution (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ} (hM : IsCompactSVD M U s V)
    {i₁ i₂ i₃ : Fin r} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (hw : ∀ k, 1 < h k) {p : ℝ≥0} (hpL : L < p)
    {e : (k : Fin (L + 1)) → Fin (h k) → ℝ} (he : ∀ k, k ≠ 0 → k ≠ Fin.last L → e k ⬝ᵥ e k = 1) {ξ η β : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hβ : 0 < β) :
    ∃ W : ℝ → Layers h, EarlyFlow p M W ∧
      W 0 = twoModeLayers (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e ξ η β ∧
      ∀ t : ℝ, 0 < t → (net (W t)).rank = 2 := by
  have hL0 : 0 < L := by omega
  have hs := hM.2.2.2.1
  have hn : ∀ k, ∃ n : Fin (h k) → ℝ, n ⬝ᵥ n = 1 ∧ e k ⬝ᵥ n = 0 := by
    intro k
    obtain ⟨n, h1, h2⟩ := exists_unit_perp (Matrix.of fun a (_ : Fin 1) => e k a) (hw k)
    exact ⟨n, h1, congrFun h2 0⟩
  choose n hn1 hn2 using hn
  set x := twoModeVector (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e 1 0 with hx
  set y := twoModeVector (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) (fun _ => 0) 0 1 with hy
  set z := twoModeVector (fun i => U i i₃) 0 (fun i => V i i₃) 0 n 1 0 with hz
  have x0 : x 0 = fun i => V i i₂ := by rw [hx, twoModeVector_zero hL0]; simp
  have xL : x (Fin.last L) = fun i => U i i₂ := by rw [hx, twoModeVector_last]; simp
  have xm : ∀ k, k ≠ 0 → k ≠ Fin.last L → x k = e k := fun k h0 h1 => twoModeVector_mid h0 h1 _ _
  have y0 : y 0 = fun i => V i i₁ := by rw [hy, twoModeVector_zero hL0]; simp
  have yL : y (Fin.last L) = fun i => U i i₁ := by rw [hy, twoModeVector_last]; simp
  have ym : ∀ k, k ≠ 0 → k ≠ Fin.last L → y k = 0 := fun k h0 h1 => twoModeVector_mid h0 h1 _ _
  have z0 : z 0 = fun i => V i i₃ := by rw [hz, twoModeVector_zero hL0]; simp
  have zL : z (Fin.last L) = fun i => U i i₃ := by rw [hz, twoModeVector_last]; simp
  have zm : ∀ k, k ≠ 0 → k ≠ Fin.last L → z k = n k := fun k h0 h1 => twoModeVector_mid h0 h1 _ _
  set b : (k : Fin (L + 1)) → Matrix (Fin (h k)) (Fin 2) ℝ := fun k => Matrix.of fun a => ![x k a, y k a] with hb
  have hbv : ∀ k (c : Fin 2 → ℝ), b k *ᵥ c = c 0 • x k + c 1 • y k := by
    intro k c; ext a
    simp only [hb, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp; ring
  have cases3 : ∀ {P : Fin (L + 1) → Prop}, P 0 → P (Fin.last L) → (∀ k, k ≠ 0 → k ≠ Fin.last L → P k) → ∀ k, P k := by
    intro P p0 pL pm k
    by_cases h0 : k = 0
    · rw [h0]; exact p0
    by_cases h1 : k = Fin.last L
    · rw [h1]; exact pL
    · exact pm k h0 h1
  have xx : ∀ k, x k ⬝ᵥ x k = 1 := cases3 (by rw [x0, col_dot hM.2.1, ite_eq_left rfl]) (by rw [xL, col_dot hM.1, ite_eq_left rfl])
    (fun k h0 h1 => by rw [xm k h0 h1]; exact he k h0 h1)
  have zz : ∀ k, z k ⬝ᵥ z k = 1 := cases3 (by rw [z0, col_dot hM.2.1, ite_eq_left rfl]) (by rw [zL, col_dot hM.1, ite_eq_left rfl])
    (fun k h0 h1 => by rw [zm k h0 h1]; exact hn1 k)
  have xz : ∀ k, x k ⬝ᵥ z k = 0 := cases3 (by rw [x0, z0, col_dot hM.2.1, ite_eq_right h23]) (by rw [xL, zL, col_dot hM.1, ite_eq_right h23])
    (fun k h0 h1 => by rw [xm k h0 h1, zm k h0 h1]; exact hn2 k)
  have yz : ∀ k, y k ⬝ᵥ z k = 0 := cases3 (by rw [y0, z0, col_dot hM.2.1, ite_eq_right h13]) (by rw [yL, zL, col_dot hM.1, ite_eq_right h13])
    (fun k h0 h1 => by rw [ym k h0 h1, zero_dotProduct])
  have hB : IsBlockFrame b z := by
    refine ⟨fun k => ?_, zz, fun k => ?_, fun k h0 h1 a => ?_⟩
    · ext j
      fin_cases j
      · exact xz k
      · exact yz k
    · rw [hbv]; simp [xx k]
    · change y k a = 0
      rw [ym k h0 h1]; rfl
  set Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![s i₂, s i₁] with hΛ
  have m1 : ∀ i, M *ᵥ (fun a => V a i) = s i • (fun a => U a i) := fun i => (svd_mulVec hM i).1
  have m2 : ∀ i, Mᵀ *ᵥ (fun a => U a i) = s i • (fun a => V a i) := fun i => (svd_mulVec hM i).2
  have carr : ∀ (M' : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (σ : ℝ),
      M' *ᵥ x 0 = s i₂ • x (Fin.last L) → M' *ᵥ y 0 = s i₁ • y (Fin.last L) → M'ᵀ *ᵥ x (Fin.last L) = s i₂ • x 0 →
      M'ᵀ *ᵥ y (Fin.last L) = s i₁ • y 0 → M' *ᵥ z 0 = σ • z (Fin.last L) → M'ᵀ *ᵥ z (Fin.last L) = σ • z 0 → Carries b z M' Λ σ := by
    intro M' σ a1 a2 a3 a4 a5 a6
    refine ⟨?_, ?_, a5, a6⟩
    · ext a j
      rw [hΛ, Matrix.mul_diagonal]
      fin_cases j
      · have := congrFun a1 a
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [mul_comm]; exact this
      · have := congrFun a2 a
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [mul_comm]; exact this
    · ext a j
      rw [hΛ, Matrix.diagonal_transpose, Matrix.mul_diagonal]
      fin_cases j
      · have := congrFun a3 a
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [mul_comm]; exact this
      · have := congrFun a4 a
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [mul_comm]; exact this
  have hc : Carries b z M Λ (s i₃) := carr M _ (by rw [x0, xL, m1]) (by rw [y0, yL, m1]) (by rw [x0, xL, m2]) (by rw [y0, yL, m2])
    (by rw [z0, zL, m1]) (by rw [z0, zL, m2])
  have sub1 : ∀ v, (M - s i₃ • Matrix.vecMulVec (z (Fin.last L)) (z 0)) *ᵥ v = M *ᵥ v - (s i₃ * (z 0 ⬝ᵥ v)) • z (Fin.last L) := by
    intro v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  have sub2 : ∀ v, (M - s i₃ • Matrix.vecMulVec (z (Fin.last L)) (z 0))ᵀ *ᵥ v = Mᵀ *ᵥ v - (s i₃ * (z (Fin.last L) ⬝ᵥ v)) • z 0 := by
    intro v
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, smul_smul]
  have hc₁ : Carries b z (M - s i₃ • Matrix.vecMulVec (z (Fin.last L)) (z 0)) Λ 0 := by
    refine carr _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sub1, dotProduct_comm, xz, mul_zero, zero_smul, sub_zero, x0, xL, m1]
    · rw [sub1, dotProduct_comm, yz, mul_zero, zero_smul, sub_zero, y0, yL, m1]
    · rw [sub2, dotProduct_comm, xz, mul_zero, zero_smul, sub_zero, x0, xL, m2]
    · rw [sub2, dotProduct_comm, yz, mul_zero, zero_smul, sub_zero, y0, yL, m2]
    · rw [sub1, zz, mul_one, z0, zL, m1, sub_self, zero_smul]
    · rw [sub2, zz, mul_one, z0, zL, m2, sub_self, zero_smul]
  set C : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun l => if l.castSucc = 0 then !![ξ, η; 0, 0] else
    if l.succ = Fin.last L then !![ξ, 0; η, 0] else !![β, 0; 0, 0] with hC
  have t0 : ∀ k : Fin (L + 1), k = 0 → twoModeVector (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e ξ η k = ξ • x k + η • y k := by
    rintro _ rfl
    rw [twoModeVector_zero hL0, x0, y0]
  have tL : ∀ k : Fin (L + 1), k = Fin.last L → twoModeVector (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e ξ η k = ξ • x k + η • y k := by
    rintro _ rfl
    rw [twoModeVector_last, xL, yL]
  have hstart : twoModeLayers (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e ξ η β = blockW b z C 0 := by
    funext l i j
    have e1 : blockW b z C 0 l i j = (x l.succ i * C l 0 0 + y l.succ i * C l 1 0) * x l.castSucc j +
        (x l.succ i * C l 0 1 + y l.succ i * C l 1 1) * y l.castSucc j := by
      change blk b z (C l) 0 l.succ l.castSucc i j = _
      rw [blk, zero_smul, add_zero]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
    rw [e1, twoModeLayers]
    by_cases h0 : l.castSucc = 0
    · have h1 : l.succ ≠ Fin.last L := fun h1 => by simp [Fin.ext_iff] at h0 h1; omega
      have hC' : C l = !![ξ, η; 0, 0] := by simp only [hC]; rw [ite_eq_left h0]
      rw [ite_eq_left (Or.inl h0), t0 _ h0, twoModeVector_mid (Fin.succ_ne_zero l) h1, xm _ (Fin.succ_ne_zero l) h1]
      simp only [show C l 0 0 = _ from congrFun (congrFun hC' 0) 0, show C l 0 1 = _ from congrFun (congrFun hC' 0) 1,
        show C l 1 0 = _ from congrFun (congrFun hC' 1) 0, show C l 1 1 = _ from congrFun (congrFun hC' 1) 1]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have h2 : l.castSucc ≠ Fin.last L := (Fin.castSucc_lt_last l).ne
      by_cases h1 : l.succ = Fin.last L
      · have hC' : C l = !![ξ, 0; η, 0] := by simp only [hC]; rw [ite_eq_right h0, ite_eq_left h1]
        rw [ite_eq_left (Or.inr h1), tL _ h1, twoModeVector_mid h0 h2, xm _ h0 h2]
        simp only [show C l 0 0 = _ from congrFun (congrFun hC' 0) 0, show C l 0 1 = _ from congrFun (congrFun hC' 0) 1,
          show C l 1 0 = _ from congrFun (congrFun hC' 1) 0, show C l 1 1 = _ from congrFun (congrFun hC' 1) 1]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · have hC' : C l = !![β, 0; 0, 0] := by simp only [hC]; rw [ite_eq_right h0, ite_eq_right h1]
        rw [ite_eq_right (not_or.2 ⟨h0, h1⟩), twoModeVector_mid h0 h2, xm _ h0 h2, twoModeVector_mid (Fin.succ_ne_zero l) h1,
          xm _ (Fin.succ_ne_zero l) h1]
        simp only [show C l 0 0 = _ from congrFun (congrFun hC' 0) 0, show C l 0 1 = _ from congrFun (congrFun hC' 0) 1,
          show C l 1 0 = _ from congrFun (congrFun hC' 1) 0, show C l 1 1 = _ from congrFun (congrFun hC' 1) 1]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
  rw [hstart]
  refine exists_rank_two hL hB hpL (hs i₃) hc hc₁ C ?_
  rw [← hstart, twoModeLayers_eq_chain]
  obtain ⟨c, hc0, h1⟩ := net_chain (y := twoModeVector (fun i => U i i₂) (fun i => U i i₁) (fun i => V i i₂) (fun i => V i i₁) e ξ η)
    (c := fun l => if l.castSucc = 0 ∨ l.succ = Fin.last L then 1 else β) hL0
    (fun k h0 h1 => by rw [twoModeVector_mid h0 h1]; exact he k h0 h1) (fun l => by split_ifs; exacts [one_pos, hβ])
  rw [h1, frob_smul_right, frob_vecMulVec_right, t0 _ rfl, tL _ rfl]
  have h2 : (M - s i₃ • Matrix.vecMulVec (z (Fin.last L)) (z 0)) *ᵥ (ξ • x 0 + η • y 0) =
      (ξ * s i₂) • x (Fin.last L) + (η * s i₁) • y (Fin.last L) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, sub1, sub1, dotProduct_comm, xz, dotProduct_comm (z 0), yz, mul_zero, zero_smul,
      sub_zero, sub_zero, x0, xL, m1, y0, yL, m1, smul_smul, smul_smul]
  rw [h2]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [xL, yL, col_dot hM.1, col_dot hM.1, col_dot hM.1, col_dot hM.1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h12, ite_eq_right h12.symm]
  have := hs i₁
  have := hs i₂
  simp only [mul_one, mul_zero, add_zero, zero_add]
  positivity

/-- **Theorem C4(iv), a family of rank one.** Let `L ≥ 2`, `1 < p < ∞` and `s_1 > s_2`, and let `e_1, …,
e_{L-1}` be unit vectors. From every start `W_1 = e_1 (ξ v_2 + η v_1)ᵀ`, `W_L = (ξ u_2 + η u_1)
e_{L-1}ᵀ`, `W_l = β e_l e_{l-1}ᵀ` for `1 < l < L`, with `ξ, η, β > 0`, some solution of the early flow
keeps this form with positive `ξ, η, β`. On it `η = C ξ ^ (s_1/s_2)` with a constant `C > 0`, so the
tangent `η/ξ` of the angle to mode 2 is `C ξ ^ (s_1/s_2 - 1)`. As long as this tangent is at most `κ`, it
lies between `C (ξ(0) + t / (1 + (κ s_1/s_2)²) ^ (1/2)) ^ (s_1/s_2 - 1)` and `C (ξ(0) + t) ^ (s_1/s_2 -
1)`. The product has rank one on this solution. If `p > L`, `r ≥ 3` and all widths are at least `r`,
another solution from the same start has a product of rank two for all `t > 0`. -/
theorem modes_rank_one_family {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 1 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (hs : s ⟨1, hr⟩ < s ⟨0, Nat.zero_lt_of_lt hr⟩) (p : ℝ≥0) (hp : 1 < p)
    (e : (k : Fin (L + 1)) → Fin (h k) → ℝ) (he : ∀ k, k ≠ 0 → k ≠ Fin.last L → e k ⬝ᵥ e k = 1)
    (ξ₀ η₀ β₀ : ℝ) (hξ : 0 < ξ₀) (hη : 0 < η₀) (hβ : 0 < β₀)
    (form : ℝ → ℝ → ℝ → Layers h)
    (hform : form = twoModeLayers (fun i => U i ⟨1, hr⟩) (fun i => U i ⟨0, Nat.zero_lt_of_lt hr⟩)
      (fun i => V i ⟨1, hr⟩) (fun i => V i ⟨0, Nat.zero_lt_of_lt hr⟩) e)
    (a : ℝ) (ha : a = s ⟨0, Nat.zero_lt_of_lt hr⟩ / s ⟨1, hr⟩) :
    (∃ (ξ η β : ℝ → ℝ) (C : ℝ), ξ 0 = ξ₀ ∧ η 0 = η₀ ∧ β 0 = β₀ ∧ 0 < C ∧
      EarlyFlow p M (fun t => form (ξ t) (η t) (β t)) ∧
      ∀ t : ℝ, 0 ≤ t → 0 < ξ t ∧ 0 < η t ∧ 0 < β t ∧ η t = C * ξ t ^ a ∧
        η t / ξ t = C * ξ t ^ (a - 1) ∧
        (∀ κ : ℝ, η t / ξ t ≤ κ →
          C * (ξ₀ + t / √(1 + (κ * a) ^ 2)) ^ (a - 1) ≤ η t / ξ t ∧
          η t / ξ t ≤ C * (ξ₀ + t) ^ (a - 1)) ∧
        (net (form (ξ t) (η t) (β t))).rank = 1) ∧
    (L < p → 3 ≤ r → (∀ k, r ≤ h k) → ∃ W : ℝ → Layers h, EarlyFlow p M W ∧ W 0 = form ξ₀ η₀ β₀ ∧
      ∀ t : ℝ, 0 < t → (net (W t)).rank = 2) := by
  have hs2 := hM.2.2.2.1 ⟨1, hr⟩
  constructor
  · obtain ⟨ξ, η, C, h1, h2, h3, h4⟩ := two_mode_scalar hs2 hs hξ hη ha
    have h5 := two_mode_flow (h := h) hL hM (i₁ := ⟨0, Nat.zero_lt_of_lt hr⟩) (i₂ := ⟨1, hr⟩) (by simp [Fin.ext_iff]) hp he
      (β := fun t => β₀ + t) (fun t ht => ⟨(h4 t ht).1, (h4 t ht).2.1, by positivity⟩) (fun t ht => (h4 t ht).2.2.2.2.1)
      (fun t ht => (h4 t ht).2.2.2.2.2.1) (fun t _ => by simpa using (hasDerivAt_id t).const_add β₀) hform
    refine ⟨ξ, η, fun t => β₀ + t, C, h1, h2, add_zero _, h3, h5.1, fun t ht => ?_⟩
    obtain ⟨a1, a2, a3, a4, -, -, a5⟩ := h4 t ht
    exact ⟨a1, a2, by positivity, a3, a4, a5, h5.2 t ht⟩
  · intro hpL hr3 hw
    rw [hform]
    exact second_solution hL hM (i₁ := ⟨0, Nat.zero_lt_of_lt hr⟩) (i₂ := ⟨1, hr⟩) (i₃ := ⟨2, hr3⟩) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (fun k => hr.trans_le (hw k)) hpL he hξ hη hβ

end

end SchattenPDeepLinearCriticalExponents
