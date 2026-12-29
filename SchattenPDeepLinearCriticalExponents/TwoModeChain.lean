/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Unstable
public import SchattenPDeepLinearCriticalExponents.DiagPath

/-!
# Chains of rank-one layers

Preparations for Theorem C4(iv) of the written proof: products and early gradients of weights all of
whose layers have rank at most one and fit together, and the steepest direction for a rank-one
gradient.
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

/-- The steepest direction for a gradient of rank one. -/
theorem rankOne_steepest {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : x ⬝ᵥ x = 1)
    (hy : y ⬝ᵥ y = 1) {C : ℝ} (hC : 0 ≤ C) : schatten p (Matrix.vecMulVec x y) ≤ 1 ∧
      dnorm p (C • Matrix.vecMulVec x y) ≤ frob (C • Matrix.vecMulVec x y) (Matrix.vecMulVec x y) := by
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have e : ∀ c : ℝ, c • Matrix.vecMulVec x y = dec (Matrix.of fun a (_ : Fin 1) => x a) (fun _ => c) (Matrix.of fun a (_ : Fin 1) => y a) := by
    intro c; ext a b
    rw [dec_apply, Fin.sum_univ_one, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.of_apply, Matrix.of_apply]; ring
  have o : ∀ {m : ℕ} {x : Fin m → ℝ}, x ⬝ᵥ x = 1 →
      (Matrix.of fun a (_ : Fin 1) => x a)ᵀ * (Matrix.of fun a (_ : Fin 1) => x a) = 1 := by
    intro m x hx; ext a b
    rw [Subsingleton.elim a b, Matrix.one_apply_eq, Matrix.mul_apply]; exact hx
  have hn : schatten p (Matrix.vecMulVec x y) = 1 := by
    have := e 1
    rw [one_smul] at this
    rw [this, schatten_dec_abs hp0 ENNReal.coe_ne_top (o hx) (o hy)]
    simp
  refine ⟨hn.le, ?_⟩
  rw [dnorm_smul hp1 hC, frob_smul_left]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h1 := e 1
  rw [one_smul] at h1
  have h2 : frob (Matrix.vecMulVec x y) (Matrix.vecMulVec x y) = 1 := by
    rw [frob_eq_sum]
    simp only [Matrix.vecMulVec_apply]
    have : ∀ a b, x a * y b * (x a * y b) = x a * x a * (y b * y b) := fun a b => by ring
    simp only [this, ← Finset.mul_sum]
    rw [show ∑ b, y b * y b = 1 from hy, ← Finset.sum_mul]
    rw [show ∑ b, x b * x b = 1 from hx, one_mul]
  rw [h2, h1, dnorm_dec_abs hp1 ENNReal.coe_ne_top (o hx) (o hy)]
  simp

/-- Weights whose layers are multiples of `y_{l+1} y_lᵀ`. -/
def chain (y : (k : Fin (L + 1)) → Fin (h k) → ℝ) (c : Fin L → ℝ) : Layers h :=
  fun l i j => c l * y l.succ i * y l.castSucc j

variable {y : (k : Fin (L + 1)) → Fin (h k) → ℝ} {c : Fin L → ℝ}

theorem lay_chain (l : Fin L) : lay (chain y c) l = c l • Matrix.vecMulVec (y l.succ) (y l.castSucc) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, ← mul_assoc]; rfl

theorem pre_chain (hy : ∀ k, k ≠ 0 → k ≠ Fin.last L → y k ⬝ᵥ y k = 1) (hc : ∀ l, 0 < c l) (l : Fin L) :
    ∃ C : ℝ, 0 < C ∧ pre (chain y c) l.succ = C • Matrix.vecMulVec (y l.succ) (y 0) := by
  have key : ∀ n (hn : n < L), ∃ C : ℝ, 0 < C ∧
      pre (chain y c) (⟨n, hn⟩ : Fin L).succ = C • Matrix.vecMulVec (y (⟨n, hn⟩ : Fin L).succ) (y 0) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨c ⟨0, hn⟩, hc _, ?_⟩
      rw [pre_succ, lay_chain]
      exact Matrix.mul_one _
    | succ n ih =>
      intro hn
      obtain ⟨C, hC, h1⟩ := ih (by omega)
      have h2 : (⟨n, by omega⟩ : Fin L).succ = (⟨n + 1, hn⟩ : Fin L).castSucc := rfl
      rw [h2] at h1
      refine ⟨c ⟨n + 1, hn⟩ * C, mul_pos (hc _) hC, ?_⟩
      rw [pre_succ, h1, lay_chain, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, hy _ ?_ ?_, one_smul, smul_smul]
      · intro h3; simp [Fin.ext_iff] at h3
      · intro h3; simp [Fin.ext_iff] at h3; omega
  exact key l l.2

theorem suf_chain (hy : ∀ k, k ≠ 0 → k ≠ Fin.last L → y k ⬝ᵥ y k = 1) (hc : ∀ l, 0 < c l) (l : Fin L) :
    ∃ C : ℝ, 0 < C ∧ suf (chain y c) l.castSucc = C • Matrix.vecMulVec (y (Fin.last L)) (y l.castSucc) := by
  have key : ∀ n (hn : n < L), ∃ C : ℝ, 0 < C ∧ suf (chain y c) (⟨L - 1 - n, by omega⟩ : Fin L).castSucc =
      C • Matrix.vecMulVec (y (Fin.last L)) (y (⟨L - 1 - n, by omega⟩ : Fin L).castSucc) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨c ⟨L - 1 - 0, by omega⟩, hc _, ?_⟩
      rw [suf_castSucc, lay_chain]
      have e : ∀ k : Fin (L + 1), k = Fin.last L → ∀ (m : ℕ) (b : Fin m → ℝ) (c : ℝ) (d : Fin L → ℝ),
          suf (chain y d) k * (c • Matrix.vecMulVec (y k) b) = c • Matrix.vecMulVec (y (Fin.last L)) b := by
        rintro _ rfl m b c d
        rw [suf_last]; exact Matrix.one_mul _
      exact e _ (Fin.ext (by simp; omega)) _ _ _ _
    | succ n ih =>
      intro hn
      obtain ⟨C, hC, h1⟩ := ih (by omega)
      have h2 : (⟨L - 1 - n, by omega⟩ : Fin L).castSucc = (⟨L - 1 - (n + 1), by omega⟩ : Fin L).succ :=
        Fin.ext (by simp; omega)
      rw [h2] at h1
      refine ⟨C * c ⟨L - 1 - (n + 1), by omega⟩, mul_pos hC (hc _), ?_⟩
      rw [suf_castSucc, h1, lay_chain, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, hy _ ?_ ?_, one_smul, smul_smul]
      · intro h3; simp [Fin.ext_iff] at h3
      · intro h3; simp [Fin.ext_iff] at h3; omega
  obtain ⟨C, hC, h1⟩ := key (L - 1 - l) (by omega)
  have h2 : (⟨L - 1 - (L - 1 - l), by omega⟩ : Fin L) = l := Fin.ext (by simp; omega)
  rw [h2] at h1
  exact ⟨C, hC, h1⟩

theorem net_chain (hL : 0 < L) (hy : ∀ k, k ≠ 0 → k ≠ Fin.last L → y k ⬝ᵥ y k = 1) (hc : ∀ l, 0 < c l) :
    ∃ C : ℝ, 0 < C ∧ net (chain y c) = C • Matrix.vecMulVec (y (Fin.last L)) (y 0) := by
  obtain ⟨C, hC, h1⟩ := pre_chain hy hc ⟨L - 1, by omega⟩
  have h2 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
  rw [h2] at h1
  exact ⟨C, hC, h1⟩

/-- The gradients of the rank-one family. -/
theorem grad_chain (hL : 2 ≤ L) (hy : ∀ k, k ≠ 0 → k ≠ Fin.last L → y k ⬝ᵥ y k = 1) (hc : ∀ l, 0 < c l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {ρ : ℝ} (hρ : 0 < ρ) {y' : (k : Fin (L + 1)) → Fin (h k) → ℝ}
    (h0 : Mᵀ *ᵥ y (Fin.last L) = ρ • y' 0) (h1 : M *ᵥ y 0 = ρ • y' (Fin.last L))
    (h2 : ∀ k, k ≠ 0 → k ≠ Fin.last L → y' k = y k) (hκ : 0 < y (Fin.last L) ⬝ᵥ M *ᵥ y 0) (l : Fin L) :
    ∃ C : ℝ, 0 < C ∧ grad M (chain y c) l = C • Matrix.vecMulVec (y' l.succ) (y' l.castSucc) := by
  rcases Nat.eq_zero_or_pos (l : ℕ) with hl | hl
  · obtain ⟨l', hl'⟩ : ∃ l' : Fin L, l.succ = l'.castSucc := ⟨⟨l + 1, by omega⟩, rfl⟩
    obtain ⟨C, hC, h3⟩ := suf_chain hy hc l'
    rw [← hl'] at h3
    have hpre : ∀ k : Fin (L + 1), k = 0 → ∀ (m : ℕ) (A : Matrix (Fin m) (Fin (h (Fin.last L))) ℝ),
        A * M * (pre (chain y c) k)ᵀ = A * M * (pre (chain y c) k)ᵀ ∧
        ∀ (b : Fin m → ℝ) (C : ℝ), A = C • Matrix.vecMulVec b (y (Fin.last L)) →
          A * M * (pre (chain y c) k)ᵀ = (C * ρ) • Matrix.vecMulVec b (y' k) := by
      rintro _ rfl m A
      refine ⟨rfl, ?_⟩
      rintro b C rfl
      rw [pre_zero, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mul, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, h0,
        mul_smul]
      congr 1
      ext i j; simp [Matrix.vecMulVec_apply]; ring
    refine ⟨C * ρ, mul_pos hC hρ, ?_⟩
    rw [grad, (hpre l.castSucc (Fin.ext hl) _ _).2 (y l.succ) C ?_, h2 l.succ (Fin.succ_ne_zero l) ?_]
    · intro h4; simp [Fin.ext_iff] at h4; omega
    · rw [h3, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  · obtain ⟨l', hl'⟩ : ∃ l' : Fin L, l.castSucc = l'.succ := ⟨⟨l - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨C, hC, h3⟩ := pre_chain hy hc l'
    rw [← hl'] at h3
    have hl0 : l.castSucc ≠ 0 := fun h4 => by simp [Fin.ext_iff] at h4; omega
    have hlL : l.castSucc ≠ Fin.last L := (Fin.castSucc_lt_last l).ne
    have h5 : M * (pre (chain y c) l.castSucc)ᵀ = (C * ρ) • Matrix.vecMulVec (y' (Fin.last L)) (y' l.castSucc) := by
      rw [h3, Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.mul_smul, Matrix.mul_vecMulVec, h1, h2 _ hl0 hlL, mul_smul]
      congr 1
      ext i j; simp [Matrix.vecMulVec_apply]; ring
    rw [grad, Matrix.mul_assoc, h5]
    by_cases h6 : l.succ = Fin.last L
    · refine ⟨C * ρ, mul_pos hC hρ, ?_⟩
      have : ∀ k : Fin (L + 1), k = Fin.last L → ∀ (n : ℕ) (b : Fin n → ℝ), (suf (chain y c) k)ᵀ * ((C * ρ) • Matrix.vecMulVec (y' (Fin.last L)) b) =
          (C * ρ) • Matrix.vecMulVec (y' k) b := by
        rintro _ rfl n b
        rw [suf_last, Matrix.transpose_one, Matrix.one_mul]
      exact this _ h6 _ _
    · obtain ⟨l'', hl''⟩ : ∃ l'' : Fin L, l.succ = l''.castSucc := ⟨⟨l + 1, by
        have : (l : ℕ) + 1 ≠ L := fun e => h6 (Fin.ext e)
        omega⟩, rfl⟩
      obtain ⟨C', hC', h7⟩ := suf_chain hy hc l''
      rw [← hl''] at h7
      have h8 : 0 < y (Fin.last L) ⬝ᵥ y' (Fin.last L) := by
        rw [h1, dotProduct_smul, smul_eq_mul] at hκ
        exact pos_of_mul_pos_right hκ hρ.le
      refine ⟨C' * (C * ρ) * (y (Fin.last L) ⬝ᵥ y' (Fin.last L)), by positivity, ?_⟩
      rw [h7, Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
        h2 _ (Fin.succ_ne_zero l) h6, Matrix.vecMulVec_smul, smul_smul, smul_smul]

end

end SchattenPDeepLinearCriticalExponents
