/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.BlockFlow

/-!
# A second solution whose product has rank two

The second part of Theorem C4(iv) of the written proof, for `L ≥ 2` and finite `p > L`. The target `M`
acts on the first block of a block frame by a `2 × 2` matrix and on the added pair of vectors by a
number `σ > 0`, and `M₁` acts on the first block in the same way and on the added pair by `0`. The
start has the form of the block frame, with added block zero and `⟨M₁, P⟩ > 0`. From it there is a
solution of the early flow for `M` whose product has rank two at every positive time. It is the limit
of a subsequence of solutions from starts with a positive added block that tends to zero.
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

theorem frob_vecMulVec_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    frob A (Matrix.vecMulVec x y) = x ⬝ᵥ (A *ᵥ y) := by
  rw [frob_eq_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.vecMulVec_apply]; ring

theorem rank_two_blocks {m n : ℕ} {x u : Fin m → ℝ} {y v : Fin n → ℝ} (hx : x ⬝ᵥ x = 1)
    (hu : u ⬝ᵥ u = 1) (hxu : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ y = 1) (hv : v ⬝ᵥ v = 1) (hyv : y ⬝ᵥ v = 0) {g D : ℝ} (hg : g ≠ 0)
    (hD : D ≠ 0) : (g • Matrix.vecMulVec x y + D • Matrix.vecMulVec u v).rank = 2 := by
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
  have e : dec (Matrix.of fun a => ![x a, u a]) ![g, D] (Matrix.of fun a => ![y a, v a]) =
      g • Matrix.vecMulVec x y + D • Matrix.vecMulVec u v := by
    ext i j
    rw [dec_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
    simp; ring
  rw [← e]
  refine rank_dec (o hx hu hxu) (o hy hv hyv) fun i => ?_
  fin_cases i
  · exact hg
  · exact hD

/-- Used to read off the rank of the product. -/
theorem net_blk (hL : 2 ≤ L) (hb : IsBlockFrame b z) (C : Fin L → Matrix (Fin 2) (Fin 2) ℝ) (d : Fin L → ℝ) :
    ∃ (g : ℝ) (α β : Fin 2 → ℝ), 0 ≤ g ∧ (b (Fin.last L) *ᵥ α) ⬝ᵥ (b (Fin.last L) *ᵥ α) = 1 ∧ (b 0 *ᵥ β) ⬝ᵥ (b 0 *ᵥ β) = 1 ∧
      net (blockW b z C d) = g • Matrix.vecMulVec (b (Fin.last L) *ᵥ α) (b 0 *ᵥ β) +
        (∏ l, d l) • Matrix.vecMulVec (z (Fin.last L)) (z 0) := by
  set l₀ : Fin L := ⟨0, by omega⟩ with hl₀
  have e0 : l₀.castSucc = 0 := rfl
  obtain ⟨K, h1⟩ := suf_blk (C := C) (d := d) hb ⟨1, by omega⟩
  have e1 : (⟨1, by omega⟩ : Fin L).castSucc = l₀.succ := rfl
  rw [e1] at h1
  obtain ⟨g, α, β, hg, hα, hβ, h2⟩ := block_factor hL hb l₀ (C l₀)
  obtain ⟨g', α', hg', hα', h3⟩ := range_unit hb (Fin.last L) (g • (K *ᵥ ((b l₀.succ)ᵀ *ᵥ (b l₀.succ *ᵥ α))))
  refine ⟨g', α', β, hg', hα', hβ, ?_⟩
  have h4 : net (blockW b z C d) = suf (blockW b z C d) l₀.succ * lay (blockW b z C d) l₀ := by
    rw [net_eq_suf, ← suf_castSucc]; rfl
  have h5 : psuf d l₀.succ * d l₀ = ∏ l, d l := by
    rw [← psuf_castSucc, ← ppre_mul_psuf d l₀.castSucc]
    have : ppre d l₀.castSucc = 1 := ppre_zero d
    rw [this, one_mul]
  rw [h4, h1, lay_blockW, blk_mul hb, h5, blk]
  congr 1
  have h6 : b (Fin.last L) * (K * ((b l₀.succ)ᵀ * b l₀.succ) * C l₀) * (b l₀.castSucc)ᵀ =
      b (Fin.last L) * K * (b l₀.succ)ᵀ * (b l₀.succ * C l₀ * (b l₀.castSucc)ᵀ) := by simp only [Matrix.mul_assoc]
  rw [h6, h2, Matrix.mul_smul, Matrix.mul_vecMulVec, ← Matrix.smul_vecMulVec, ← Matrix.smul_vecMulVec, ← h3]
  congr 1
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The limit in the second part of Theorem C4(iv). -/
theorem exists_rank_two (hL : 2 ≤ L) (hb : IsBlockFrame b z) {p : ℝ≥0} (hpL : L < p)
    {M M₁ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Λ : Matrix (Fin 2) (Fin 2) ℝ} {σ : ℝ} (hσ : 0 < σ) (hM : Carries b z M Λ σ)
    (hM₁ : Carries b z M₁ Λ 0) (C : Fin L → Matrix (Fin 2) (Fin 2) ℝ) (hf : 0 < frob M₁ (net (blockW b z C 0))) :
    ∃ W : ℝ → Layers h, EarlyFlow p M W ∧ W 0 = blockW b z C 0 ∧ ∀ t : ℝ, 0 < t → (net (W t)).rank = 2 := by
  have hp : 1 < p := by
    rw [← NNReal.coe_lt_coe]; push_cast
    have h1 : (L : ℝ) < p := by exact_mod_cast hpL
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hlin : ∀ κ : ℝ, blockW b z C (fun _ => κ) = blockW b z C 0 + κ • blockW b z 0 1 := by
    intro κ; funext l
    change blk b z (C l) κ l.succ l.castSucc = blk b z (C l) 0 l.succ l.castSucc + κ • blk b z 0 1 l.succ l.castSucc
    simp [blk]
  set κ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hκ
  have hκ0 : ∀ n, 0 < κ n := fun n => Nat.one_div_pos_of_nat
  have hκ1 : ∀ n, κ n ≤ 1 := fun n => by
    simp only [hκ]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  choose Y h1 h2 h3 using fun n => exists_block_flow hL hb hp hM hM₁ (w := blockW b z C fun _ => κ n) ⟨C, _, rfl⟩
  have hlim : Tendsto (fun n => Y n 0) atTop (𝓝 (blockW b z C 0)) := by
    simp only [h2, hlin]
    have h4 : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (h4.smul_const (blockW b z 0 1)).const_add (blockW b z C 0)
  obtain ⟨φ, W, -, h5, h6, h7⟩ := exists_limit_gflow hp1 M (c := fun _ => 0) tendsto_const_nhds h1 hlim
  have hpt : ∀ t, 0 ≤ t → Tendsto (fun n => Y (φ n) t) atTop (𝓝 (W t)) := fun t ht => (h7 t).tendsto_at ⟨ht, le_rfl⟩
  have hWS : ∀ t, 0 ≤ t → W t ∈ blockS b z := fun t ht =>
    (blockS b z).closed_of_finiteDimensional.mem_of_tendsto (hpt t ht) (Eventually.of_forall fun n => h3 _ t ht)
  have hco : ∀ l, Continuous fun W : Layers h => dco z W l := fun l => by
    have : Continuous fun W : Layers h => z l.succ ⬝ᵥ (lay W l *ᵥ z l.castSucc) :=
      continuous_const.dotProduct ((continuous_lay l).matrix_mulVec continuous_const)
    exact this
  have hpos : ∀ T, 0 < T → ∀ l, 0 < dco z (W T) l := by
    intro T hT l
    set R₀ := ‖blockW b z C 0‖ + ‖blockW b z (0 : Fin L → Matrix (Fin 2) (Fin 2) ℝ) 1‖ + layBound h * T with hR₀
    have hbd : ∀ n t, 0 ≤ t → t ≤ T → ‖Y n t‖ ≤ R₀ := by
      intro n t ht htT
      have h8 := (h1 n).speed hp1 |>.norm_sub_le hp0 le_rfl ht
      have h9 : ‖Y n 0‖ ≤ ‖blockW b z C 0‖ + ‖blockW b z (0 : Fin L → Matrix (Fin 2) (Fin 2) ℝ) 1‖ := by
        rw [h2, hlin]
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hκ0 n)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hκ1 n)
      have h10 : layBound h * (t - 0) ≤ layBound h * T := mul_le_mul_of_nonneg_left (by linarith) (layBound_nonneg h)
      have h11 : ‖Y n t‖ ≤ ‖Y n t - Y n 0‖ + ‖Y n 0‖ := by simpa using norm_add_le (Y n t - Y n 0) (Y n 0)
      linarith
    obtain ⟨R, hR⟩ : ∃ R, ∀ x ∈ Metric.closedBall (0 : Layers h) R₀, ∑ l, dnorm p (grad M x l) ≤ R := by
      obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : Layers h) R₀).bddAbove_image
        (f := fun x => ∑ l, dnorm p (grad M x l)) (continuous_finsetSum _ fun l _ => continuous_dnorm_grad hp1 M l).continuousOn
      exact ⟨R, fun x hx => hR ⟨x, hx, rfl⟩⟩
    obtain ⟨m, hm, h12⟩ := block_lower hL hb hpL hσ hM hM₁ hT (R := max R 1) (by positivity)
    have h13 : ∀ n, m ≤ dco z (Y n T) l := fun n => h12 (Y n) (h1 n) (h3 n) (fun l => by rw [h2, dco_blockW hb]; exact hκ0 n)
      (fun t ht htT l => (Finset.single_le_sum (f := fun l => dnorm p (grad M (Y n t) l)) (fun _ _ => dnorm_nonneg _ _) (Finset.mem_univ l)).trans
        ((hR _ (by rw [mem_closedBall_zero_iff]; exact hbd n t ht htT)).trans (le_max_left _ _))) l
    exact hm.trans_le (ge_of_tendsto (((hco l).tendsto _).comp (hpt T hT.le)) (Eventually.of_forall fun n => h13 _))
  refine ⟨W, earlyFlow_iff_gflow.2 h5, h6, fun t ht => ?_⟩
  have h8 := first_block_mono hL hb hp hσ hM hM₁ h5 hWS hpos ht.le
  rw [h6] at h8
  have h9 := hpos t ht
  obtain ⟨C', d', h10⟩ := hWS t ht.le
  rw [h10] at h8 h9 ⊢
  obtain ⟨g, α, β, hg, hα, hβ, h11⟩ := net_blk hL hb C' d'
  have hperp : ∀ (k : Fin (L + 1)) (α : Fin 2 → ℝ), (b k *ᵥ α) ⬝ᵥ z k = 0 := by
    intro k α
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hb.1, zero_dotProduct]
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [h11, zero_smul, zero_add, frob_smul_right, frob_vecMulVec_right, hM₁.2.2.1, zero_smul, dotProduct_zero, mul_zero] at h8
    linarith
  have hD : ∏ l, d' l ≠ 0 := (Finset.prod_pos fun l _ => by have := h9 l; rwa [dco_blockW hb] at this).ne'
  rw [h11]
  exact rank_two_blocks hα (hb.2.1 _) (hperp _ _) hβ (hb.2.1 _) (hperp _ _) hg0 hD

end

end SchattenPDeepLinearCriticalExponents
