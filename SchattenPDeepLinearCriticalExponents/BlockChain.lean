/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.TwoModeChain

/-!
# Weights with an added block

Preparations for the second solution in Theorem C4(iv) of the written proof: weights whose layers
consist of a `2 × 2` block in a given frame and a multiple of a rank-one matrix orthogonal to it,
their products and their early gradients.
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

/-- One two-column matrix `b k` and one vector `z k` for every width: `z k` is a unit vector orthogonal to the columns
of `b k`, the first column of `b k` is a unit vector, and the second one vanishes at all widths but the first and
the last. -/
def IsBlockFrame (b : (k : Fin (L + 1)) → Matrix (Fin (h k)) (Fin 2) ℝ) (z : (k : Fin (L + 1)) → Fin (h k) → ℝ) : Prop :=
  (∀ k, (b k)ᵀ *ᵥ z k = 0) ∧ (∀ k, z k ⬝ᵥ z k = 1) ∧ (∀ k, (b k *ᵥ Pi.single 0 1) ⬝ᵥ (b k *ᵥ Pi.single 0 1) = 1) ∧
    ∀ k, k ≠ 0 → k ≠ Fin.last L → ∀ a, b k a 1 = 0

/-- The matrix `b_k C b_{k'}ᵀ + d z_k z_{k'}ᵀ`. -/
def blk (b : (k : Fin (L + 1)) → Matrix (Fin (h k)) (Fin 2) ℝ) (z : (k : Fin (L + 1)) → Fin (h k) → ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (k k' : Fin (L + 1)) : Matrix (Fin (h k)) (Fin (h k')) ℝ :=
  b k * C * (b k')ᵀ + d • Matrix.vecMulVec (z k) (z k')

variable {b : (k : Fin (L + 1)) → Matrix (Fin (h k)) (Fin 2) ℝ} {z : (k : Fin (L + 1)) → Fin (h k) → ℝ}

theorem blk_transpose (C : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (k k' : Fin (L + 1)) :
    (blk b z C d k k')ᵀ = blk b z Cᵀ d k' k := by
  rw [blk, blk, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem perp_mul (hb : IsBlockFrame b z) (k : Fin (L + 1)) {m n : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ) (x : Fin n → ℝ) :
    A * (b k)ᵀ * Matrix.vecMulVec (z k) x = 0 ∧ Matrix.vecMulVec x (z k) * (b k * Aᵀ) = 0 := by
  constructor
  · rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, hb.1, Matrix.zero_vecMulVec, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hb.1]
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

theorem blk_mul (hb : IsBlockFrame b z) (C C' : Matrix (Fin 2) (Fin 2) ℝ) (d d' : ℝ) (k k' k'' : Fin (L + 1)) :
    blk b z C d k k' * blk b z C' d' k' k'' = blk b z (C * ((b k')ᵀ * b k') * C') (d * d') k k'' := by
  have h1 := (perp_mul hb k' (b k * C) (z k'')).1
  have h2 := (perp_mul hb k' (b k'' * C'ᵀ) (z k)).2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc (b k')] at h2
  simp only [blk]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, h1, smul_zero, add_zero, Matrix.smul_mul, h2, smul_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, hb.2.1, one_smul, smul_smul]
  congr 1
  simp only [Matrix.mul_assoc]

/-- Weights all of whose layers have the block form. -/
def blockW (b : (k : Fin (L + 1)) → Matrix (Fin (h k)) (Fin 2) ℝ) (z : (k : Fin (L + 1)) → Fin (h k) → ℝ)
    (C : Fin L → Matrix (Fin 2) (Fin 2) ℝ) (d : Fin L → ℝ) : Layers h :=
  fun l => blk b z (C l) (d l) l.succ l.castSucc

variable {C : Fin L → Matrix (Fin 2) (Fin 2) ℝ} {d : Fin L → ℝ}

theorem lay_blockW (l : Fin L) : lay (blockW b z C d) l = blk b z (C l) (d l) l.succ l.castSucc := rfl

theorem pre_blk (hb : IsBlockFrame b z) (l : Fin L) :
    ∃ K, pre (blockW b z C d) l.succ = blk b z K (ppre d l.succ) l.succ 0 := by
  have key : ∀ n (hn : n < L), ∃ K, pre (blockW b z C d) (⟨n, hn⟩ : Fin L).succ =
      blk b z K (ppre d (⟨n, hn⟩ : Fin L).succ) (⟨n, hn⟩ : Fin L).succ 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨C ⟨0, hn⟩, ?_⟩
      have e2 : ppre d (⟨0, hn⟩ : Fin L).castSucc = 1 := ppre_zero _
      rw [pre_succ, lay_blockW, ppre_succ, e2, mul_one]
      exact Matrix.mul_one _
    | succ n ih =>
      intro hn
      obtain ⟨K, h1⟩ := ih (by omega)
      have h2 : (⟨n, by omega⟩ : Fin L).succ = (⟨n + 1, hn⟩ : Fin L).castSucc := rfl
      rw [h2] at h1
      exact ⟨_, by rw [pre_succ, h1, lay_blockW, blk_mul hb, ppre_succ]⟩
  exact key l l.2

theorem suf_blk (hb : IsBlockFrame b z) (l : Fin L) :
    ∃ K, suf (blockW b z C d) l.castSucc = blk b z K (psuf d l.castSucc) (Fin.last L) l.castSucc := by
  have key : ∀ n (hn : n < L), ∃ K, suf (blockW b z C d) (⟨L - 1 - n, by omega⟩ : Fin L).castSucc =
      blk b z K (psuf d (⟨L - 1 - n, by omega⟩ : Fin L).castSucc) (Fin.last L) (⟨L - 1 - n, by omega⟩ : Fin L).castSucc := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨C ⟨L - 1 - 0, by omega⟩, ?_⟩
      rw [suf_castSucc, lay_blockW, psuf_castSucc]
      have e : ∀ k : Fin (L + 1), k = Fin.last L → ∀ (K : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (k' : Fin (L + 1)),
          suf (blockW b z C d) k * blk b z K c k k' = blk b z K (psuf d k * c) (Fin.last L) k' := by
        rintro _ rfl K c k'
        rw [suf_last, psuf_last, one_mul]; exact Matrix.one_mul _
      exact e _ (Fin.ext (by simp; omega)) _ _ _
    | succ n ih =>
      intro hn
      obtain ⟨K, h1⟩ := ih (by omega)
      have h2 : (⟨L - 1 - n, by omega⟩ : Fin L).castSucc = (⟨L - 1 - (n + 1), by omega⟩ : Fin L).succ :=
        Fin.ext (by simp; omega)
      rw [h2] at h1
      exact ⟨_, by rw [suf_castSucc, h1, lay_blockW, blk_mul hb, psuf_castSucc]⟩
  obtain ⟨K, h1⟩ := key (L - 1 - l) (by omega)
  have h2 : (⟨L - 1 - (L - 1 - l), by omega⟩ : Fin L) = l := Fin.ext (by simp; omega)
  rw [h2] at h1
  exact ⟨K, h1⟩

/-- The target maps the first frame to the last one: `M b_0 = b_L Λ` and `M z_0 = σ z_L`, and the same for `Mᵀ`. -/
def Carries (b : (k : Fin (L + 1)) → Matrix (Fin (h k)) (Fin 2) ℝ) (z : (k : Fin (L + 1)) → Fin (h k) → ℝ)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Λ : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) : Prop :=
  M * b 0 = b (Fin.last L) * Λ ∧ Mᵀ * b (Fin.last L) = b 0 * Λᵀ ∧ M *ᵥ z 0 = σ • z (Fin.last L) ∧
    Mᵀ *ᵥ z (Fin.last L) = σ • z 0

theorem carries_left {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Λ : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ}
    (hM : Carries b z M Λ σ) (K : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (k : Fin (L + 1)) :
    M * blk b z K c 0 k = blk b z (Λ * K) (σ * c) (Fin.last L) k := by
  rw [blk, blk, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM.1, Matrix.mul_smul, Matrix.mul_vecMulVec, hM.2.2.1,
    Matrix.smul_vecMulVec, smul_smul, mul_comm c σ, Matrix.mul_assoc (b (Fin.last L))]

theorem carries_right {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Λ : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ}
    (hM : Carries b z M Λ σ) (K : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (k : Fin (L + 1)) :
    blk b z K c k (Fin.last L) * M = blk b z (K * Λ) (σ * c) k 0 := by
  have h1 : (b (Fin.last L))ᵀ * M = Λ * (b 0)ᵀ := by
    have := congrArg Matrix.transpose hM.2.1
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose] at this
  rw [blk, blk, Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hM.2.2.2,
    Matrix.vecMulVec_smul, smul_smul, mul_comm c σ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- The block form of the gradients, for `block_direction`. -/
theorem grad_blk (hL : 2 ≤ L) (hb : IsBlockFrame b z) (l : Fin L) :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ, Φ 0 = 0 ∧
      ∀ (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Λ : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ), Carries b z M Λ σ →
        grad M (blockW b z C d) l = blk b z (Φ Λ) (σ * ∏ j ∈ Finset.univ.erase l, d j) l.succ l.castSucc := by
  rcases Nat.eq_zero_or_pos (l : ℕ) with hl | hl
  · obtain ⟨l', hl'⟩ : ∃ l' : Fin L, l.succ = l'.castSucc := ⟨⟨l + 1, by omega⟩, rfl⟩
    obtain ⟨K, h1⟩ := suf_blk (C := C) (d := d) hb l'
    rw [← hl'] at h1
    refine ⟨fun Λ => Kᵀ * Λ, Matrix.mul_zero _, fun M Λ σ hM => ?_⟩
    have h2 : ∀ k : Fin (L + 1), k = 0 → blk b z Kᵀ (psuf d l.succ) l.succ (Fin.last L) * M * (pre (blockW b z C d) k)ᵀ =
        blk b z (Kᵀ * Λ) (σ * (ppre d k * psuf d l.succ)) l.succ k := by
      rintro _ rfl
      rw [pre_zero, Matrix.transpose_one, Matrix.mul_one, carries_right hM, ppre_zero, one_mul]
    rw [grad, h1, blk_transpose, h2 _ (Fin.ext hl), ppre_mul_psuf_succ]
  · obtain ⟨l', hl'⟩ : ∃ l' : Fin L, l.castSucc = l'.succ := ⟨⟨l - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨K, h1⟩ := pre_blk (C := C) (d := d) hb l'
    rw [← hl'] at h1
    by_cases h6 : l.succ = Fin.last L
    · refine ⟨fun Λ => Λ * Kᵀ, Matrix.zero_mul _, fun M Λ σ hM => ?_⟩
      have h2 : ∀ k : Fin (L + 1), k = Fin.last L → (suf (blockW b z C d) k)ᵀ * M * blk b z Kᵀ (ppre d l.castSucc) 0 l.castSucc =
          blk b z (Λ * Kᵀ) (σ * (ppre d l.castSucc * psuf d k)) k l.castSucc := by
        rintro _ rfl
        rw [suf_last, Matrix.transpose_one, Matrix.one_mul, carries_left hM, psuf_last, mul_one]
      rw [grad, h1, blk_transpose, h2 _ h6, ppre_mul_psuf_succ]
    · obtain ⟨l'', hl''⟩ : ∃ l'' : Fin L, l.succ = l''.castSucc := ⟨⟨l + 1, by
        have : (l : ℕ) + 1 ≠ L := fun e => h6 (Fin.ext e)
        omega⟩, rfl⟩
      obtain ⟨K', h7⟩ := suf_blk (C := C) (d := d) hb l''
      rw [← hl''] at h7
      refine ⟨fun Λ => K'ᵀ * ((b (Fin.last L))ᵀ * b (Fin.last L)) * (Λ * Kᵀ), by simp, fun M Λ σ hM => ?_⟩
      rw [grad, h1, h7, blk_transpose, blk_transpose, Matrix.mul_assoc, carries_left hM, blk_mul hb]
      rw [← ppre_mul_psuf_succ]
      congr 1; ring

/-- Used to normalise the vectors of a rank-one block. -/
theorem range_unit (hb : IsBlockFrame b z) (k : Fin (L + 1)) (c : Fin 2 → ℝ) :
    ∃ (g : ℝ) (β : Fin 2 → ℝ), 0 ≤ g ∧ (b k *ᵥ β) ⬝ᵥ (b k *ᵥ β) = 1 ∧ b k *ᵥ c = g • (b k *ᵥ β) := by
  set w := b k *ᵥ c with hw
  by_cases h0 : w = 0
  · exact ⟨0, Pi.single 0 1, le_rfl, hb.2.2.1 k, by rw [h0, zero_smul]⟩
  have h1 : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (by rwa [Ne, dotProduct_self_eq_zero]))
  have h2 : 0 < √(w ⬝ᵥ w) := Real.sqrt_pos.2 h1
  refine ⟨√(w ⬝ᵥ w), (√(w ⬝ᵥ w))⁻¹ • c, h2.le, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, ← hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nth_rewrite 3 [← Real.mul_self_sqrt h1.le]
    field_simp
  · rw [Matrix.mulVec_smul, ← hw, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]

theorem mul_single_col {m n : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ) (B : Matrix (Fin n) (Fin 2) ℝ) (hB : ∀ a, B a 1 = 0)
    (K : Matrix (Fin 2) (Fin 2) ℝ) : A * K * Bᵀ = Matrix.vecMulVec (A *ᵥ fun i => K i 0) (B *ᵥ Pi.single 0 1) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, hB]
  simp

/-- Used to find the steepest direction of a layer by `two_block_steepest`. -/
theorem block_factor (hL : 2 ≤ L) (hb : IsBlockFrame b z) (l : Fin L) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ (g : ℝ) (α β : Fin 2 → ℝ), 0 ≤ g ∧ (b l.succ *ᵥ α) ⬝ᵥ (b l.succ *ᵥ α) = 1 ∧ (b l.castSucc *ᵥ β) ⬝ᵥ (b l.castSucc *ᵥ β) = 1 ∧
      b l.succ * K * (b l.castSucc)ᵀ = g • Matrix.vecMulVec (b l.succ *ᵥ α) (b l.castSucc *ᵥ β) := by
  by_cases h1 : l.succ = Fin.last L
  · have h2 : l.castSucc ≠ 0 := fun h0 => by simp [Fin.ext_iff] at h0 h1; omega
    obtain ⟨g, α, hg, hα, h3⟩ := range_unit hb l.succ (fun i => K i 0)
    refine ⟨g, α, Pi.single 0 1, hg, hα, hb.2.2.1 _, ?_⟩
    rw [mul_single_col _ _ (hb.2.2.2 _ h2 (Fin.castSucc_lt_last l).ne), h3, Matrix.smul_vecMulVec]
  · obtain ⟨g, β, hg, hβ, h3⟩ := range_unit hb l.castSucc (fun i => Kᵀ i 0)
    refine ⟨g, Pi.single 0 1, β, hg, hb.2.2.1 _, hβ, ?_⟩
    have h4 := congrArg Matrix.transpose (mul_single_col (b l.castSucc) _ (hb.2.2.2 _ (Fin.succ_ne_zero l) h1) Kᵀ)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.transpose_vecMulVec,
      h3, Matrix.vecMulVec_smul, ← Matrix.mul_assoc] at h4
    exact h4

end

end SchattenPDeepLinearCriticalExponents
