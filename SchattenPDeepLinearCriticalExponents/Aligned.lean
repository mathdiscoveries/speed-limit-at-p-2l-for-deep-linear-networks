/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.AlignedODE
public import SchattenPDeepLinearCriticalExponents.Scheme

/-!
# Existence of aligned balanced solutions

The existence part of Lemma 8 of the written proof, for `L ≥ 2` and `1 < p < ∞`: if the columns of
the frame `Q` are matching singular vectors of `M`, then from every balanced start `diagLayers Q w`
some solution of the flow stays balanced and diagonal in this frame. Uniqueness is in
`AlignedUnique.lean`.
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

theorem frame_of_aligned {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ}
    {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ} (hM : IsCompactSVD M U s V)
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsAlignedFrame U V Q) : IsSingularFrame M s Q := by
  obtain ⟨hU, hV, -, -, rfl⟩ := hM
  obtain ⟨h1, rfl, rfl⟩ := hQ
  refine ⟨h1, ?_, ?_⟩
  · rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- Gives steepest directions that are diagonal in the frame, for the existence part of Lemma 8. -/
theorem dec_steepest {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (a : Fin r → ℝ) :
    schatten p (dec U (fun i => (nrm p a)⁻¹ * ph p (a i)) V) ≤ 1 ∧
      dnorm p (dec U a V) ≤ frob (dec U a V) (dec U (fun i => (nrm p a)⁻¹ * ph p (a i)) V) := by
  rw [← sdir_dec_signed hp hU hV]
  obtain ⟨h1, h2⟩ := sdir_spec (coe_gt hp) (dec U a V)
  exact ⟨h1, h2.ge⟩

/-- Shows that the diagonal weights contain steepest directions, as `exists_gflow_mem` needs. -/
theorem diag_ascent (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q) (c : ℝ)
    (v : Fin L → Fin r → ℝ) (X : Fin L → Fin r → ℝ)
    (hX : X = fun l i => (nrm p fun i => (s i - c * ∏ j, v j i) * ∏ j ∈ Finset.univ.erase l, v j i)⁻¹ *
      ph p ((s i - c * ∏ j, v j i) * ∏ j ∈ Finset.univ.erase l, v j i)) :
    (∀ l, schatten p (lay (diagLayers Q X) l) ≤ 1) ∧
      rate p M c (diagLayers Q v) ≤ dpot M c (diagLayers Q v) (diagLayers Q X) := by
  have h1 := fun l => dec_steepest hp (hQ.1 l.succ) (hQ.1 l.castSucc)
    fun i => (s i - c * ∏ j, v j i) * ∏ j ∈ Finset.univ.erase l, v j i
  subst hX
  refine ⟨fun l => (h1 l).1, Finset.sum_le_sum fun l _ => ?_⟩
  rw [grad_res_diag hL hQ]
  exact (h1 l).2

/-- Existence in Lemma 8. -/
theorem exists_aligned (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {s : Fin r → ℝ} {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsSingularFrame M s Q)
    (w : Fin r → ℝ) : ∃ u : ℝ → Fin r → ℝ, Flow p M (fun t => diagLayers Q fun _ => u t) ∧ u 0 = w := by
  have hL0 : 0 < L := by omega
  let A : (Fin r → ℝ) →ₗ[ℝ] Layers h := (diagLin Q).comp (LinearMap.pi fun _ => LinearMap.id)
  have hA : ∀ u, A u = diagLayers Q fun _ => u := fun u => rfl
  obtain ⟨Y, h1, h2, h3⟩ := exists_gflow_mem (coe_gt hp) M 1 (LinearMap.range A) (by
    rintro _ ⟨u, rfl⟩
    have h4 := diag_ascent hL hp hQ 1 (fun _ => u) _ rfl
    have h5 : (fun (l : Fin L) i => (nrm p fun i => (s i - 1 * ∏ j : Fin L, u i) * ∏ j ∈ Finset.univ.erase l, u i)⁻¹ *
        ph p ((s i - 1 * ∏ j : Fin L, u i) * ∏ j ∈ Finset.univ.erase l, u i)) =
        fun _ i => (nrm p (gam L s u))⁻¹ * ph p (gam L s u i) := by
      funext l i
      have : (fun i => (s i - 1 * ∏ j : Fin L, u i) * ∏ j ∈ Finset.univ.erase l, u i) = gam L s u := by
        funext i
        rw [Finset.prod_const, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
          Fintype.card_fin, one_mul, gam]
      rw [this, ← congrFun this i]
    rw [h5] at h4
    exact ⟨_, ⟨_, rfl⟩, h4⟩) (w := A w) ⟨w, rfl⟩
  choose! u hu using fun t ht => LinearMap.mem_range.1 (h3 t ht)
  have hY : ∀ t, 0 ≤ t → diagLayers Q (fun _ => u t) = Y t := hu
  refine ⟨u, ?_, ?_⟩
  · rw [flow_iff_gflow]
    exact h1.congr (coe_gt hp) hY
  · have h4 := diagLayers_injective hQ.1 ((hY 0 le_rfl).trans (h2.trans (hA w)))
    exact congrFun h4 ⟨0, hL0⟩

end

end SchattenPDeepLinearCriticalExponents
