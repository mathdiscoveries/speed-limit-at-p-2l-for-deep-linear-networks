/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.MaxStable

/-!
# Members of K that are not maximal are not stable

The last part of Theorem C2 of the written proof, for `L ≥ 2`, `1 < p < ∞`, a target of rank `r ≥ 1`
and widths at least `r`: three kinds of small perturbations increase the alignment at every member
of `K` that is not maximal, and from starts with a larger alignment `W(t) / t` does not converge to
this member.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

theorem dec_apply {m n : ℕ} (U : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin m) (y : Fin n) : dec U a V x y = ∑ i, U x i * a i * V y i := by
  rw [dec, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

theorem frob_dec_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) : frob M (dec U a V) = ∑ i, (Uᵀ * M * V) i i * a i := by
  rw [dec, frob_mul_right, frob_comm, Matrix.transpose_transpose, frob, Matrix.transpose_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_transpose, Matrix.mul_assoc, Matrix.diagonal_mul, mul_comm, Matrix.mul_assoc]

theorem schatten_lay_diag {p : ℝ≥0} (hp : 1 < p) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ}
    (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (l : Fin L) :
    schatten p (lay (diagLayers Q fun _ => w) l) = (∑ i, w i ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
  rw [lay_diagLayers, schatten_dec (zero_lt_one.trans (coe_gt hp)).ne' ENNReal.coe_ne_top (hQ _) (hQ _) hw]
  rfl

theorem align_diag (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ}
    (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    align p M (diagLayers Q fun _ => w) =
      (∑ i, ((Q (Fin.last L))ᵀ * M * Q 0) i i * w i ^ L) / ((∑ i, w i ^ (p : ℝ)) ^ (1 / (p : ℝ))) ^ L := by
  rw [align, net_diag hL hQ, frob_dec_right]
  have : ∏ l, schatten p (Matrix.of (diagLayers Q (fun _ => w) l)) = ((∑ i, w i ^ (p : ℝ)) ^ (1 / (p : ℝ))) ^ L := by
    rw [Finset.prod_congr rfl fun l _ => schatten_lay_diag hp hQ hw l]; simp
  rw [this]; simp

theorem singular_diag {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M d Q) (i : Fin k) :
    ((Q (Fin.last L))ᵀ * M * Q 0) i i = d i := by
  rw [Matrix.mul_assoc, hQ.2.1, ← Matrix.mul_assoc, hQ.1, Matrix.one_mul, Matrix.diagonal_apply_eq]

theorem lay_ne_zero_of_schatten {p : ℝ≥0∞} (hp : p ≠ 0) {W : Layers h} {l : Fin L} (hW : 0 < schatten p (lay W l)) :
    W l ≠ 0 := fun h0 => by
  have : lay W l = 0 := h0
  rw [this, schatten_zero hp] at hW
  exact lt_irrefl _ hW

/-- One more column. -/
def ext1 {m : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) (n : Fin m → ℝ) : Matrix (Fin m) (Fin (k + 1)) ℝ :=
  fun a => Fin.snoc (α := fun _ => ℝ) (Q a) (n a)

theorem ext1_castSucc {m : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) (n : Fin m → ℝ) (a : Fin m) (i : Fin k) :
    ext1 Q n a i.castSucc = Q a i := Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem ext1_last {m : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) (n : Fin m → ℝ) (a : Fin m) :
    ext1 Q n a (Fin.last k) = n a := Fin.snoc_last (α := fun _ => ℝ) _ _

theorem ext1_orth {m : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ} {n : Fin m → ℝ} (hQ : Qᵀ * Q = 1) (hn : n ⬝ᵥ n = 1)
    (hQn : Qᵀ *ᵥ n = 0) : (ext1 Q n)ᵀ * ext1 Q n = 1 := by
  have h0 : ∀ i, ∑ a, Q a i * n a = 0 := fun i => congrFun hQn i
  have h1 : ∀ i j, ∑ a, Q a i * Q a j = (1 : Matrix (Fin k) (Fin k) ℝ) i j := fun i j => by
    rw [← hQ, Matrix.mul_apply]; rfl
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [ext1_last, Matrix.one_apply_eq]; exact hn
  · simp only [ext1_last, ext1_castSucc]
    rw [Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne', ← h0 j]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · simp only [ext1_last, ext1_castSucc]
    rw [Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne, h0 i]
  · simp only [ext1_castSucc, h1, Matrix.one_apply, Fin.castSucc_inj]

theorem dec_ext1 {m n : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) (u : Fin m → ℝ) (Q' : Matrix (Fin n) (Fin k) ℝ)
    (v : Fin n → ℝ) (a : Fin k → ℝ) (α : ℝ) :
    dec (ext1 Q u) (Fin.snoc (α := fun _ => ℝ) a α) (ext1 Q' v) = dec Q a Q' + α • Matrix.vecMulVec u v := by
  ext x y
  rw [dec_apply, Fin.sum_univ_castSucc, Matrix.add_apply, dec_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  simp only [ext1_castSucc, ext1_last, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul]
  ring

theorem mul_ext1 {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin k) ℝ} {u : Fin m → ℝ}
    {Q' : Matrix (Fin n) (Fin k) ℝ} {v : Fin n → ℝ} {d : Fin k → ℝ} {δ : ℝ} (h1 : M * Q' = Q * Matrix.diagonal d)
    (h2 : M *ᵥ v = δ • u) :
    M * ext1 Q' v = ext1 Q u * Matrix.diagonal (Fin.snoc (α := fun _ => ℝ) d δ) := by
  ext x i
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [ext1_last, Fin.snoc_last]
    have := congrFun h2 x
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at this
    exact this
  · simp only [ext1_castSucc, Fin.snoc_castSucc]
    have := congrFun (congrFun h1 x) i
    rwa [Matrix.mul_diagonal, Matrix.mul_apply] at this

theorem exists_unit_perp {m : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) (hk : k < m) :
    ∃ n : Fin m → ℝ, n ⬝ᵥ n = 1 ∧ Qᵀ *ᵥ n = 0 := by
  have h1 : LinearMap.ker (Matrix.mulVecLin Qᵀ) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  have h2 : Qᵀ *ᵥ x = 0 := hx
  have h3 : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => hx0 ?_
    exact dotProduct_self_eq_zero.1 h0.symm
  refine ⟨(√(x ⬝ᵥ x))⁻¹ • x, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt h3.le, inv_mul_cancel₀ h3.ne']
  · rw [Matrix.mulVec_smul, h2, smul_zero]

/-- Used in the third perturbation. -/
theorem exists_top_pair {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    ∃ (u : Fin m → ℝ) (v : Fin n → ℝ), u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ M *ᵥ v = sval M 0 • u ∧ Mᵀ *ᵥ u = sval M 0 • v := by
  have hK := svdK_pos_of_ne hM
  obtain ⟨hU, hV, -, -, hMe⟩ := isCompactSVD_svd M
  have h1 : M * svdV M = svdU M * Matrix.diagonal fun i : Fin (svdK M) => sval M i := by
    exact (congrArg (fun Z => Z * svdV M) hMe).trans (dec_mul_frame hV _)
  have h2 : Mᵀ * svdU M = svdV M * Matrix.diagonal fun i : Fin (svdK M) => sval M i := by
    have : Mᵀ = dec (svdV M) (fun i : Fin (svdK M) => sval M i) (svdU M) :=
      (congrArg Matrix.transpose hMe).trans (dec_transpose _ _ _)
    rw [this, dec_mul_frame hU]
  refine ⟨fun a => svdU M a ⟨0, hK⟩, fun a => svdV M a ⟨0, hK⟩, ?_, ?_, ?_, ?_⟩
  · have := congrFun (congrFun hU ⟨0, hK⟩) ⟨0, hK⟩
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  · have := congrFun (congrFun hV ⟨0, hK⟩) ⟨0, hK⟩
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  · ext a
    have := congrFun (congrFun h1 a) ⟨0, hK⟩
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]; exact this
  · ext a
    have := congrFun (congrFun h2 a) ⟨0, hK⟩
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]; exact this

theorem perp_of_singular {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin k) ℝ}
    {Q' : Matrix (Fin n) (Fin k) ℝ} {d : Fin k → ℝ} (h1 : M * Q' = Q * Matrix.diagonal d)
    (h2 : Mᵀ * Q = Q' * Matrix.diagonal d) {u : Fin m → ℝ} {v : Fin n → ℝ} {δ : ℝ} (h3 : M *ᵥ v = δ • u)
    (h4 : Mᵀ *ᵥ u = δ • v) (hd : ∀ i, d i ^ 2 ≠ δ ^ 2) : Qᵀ *ᵥ u = 0 ∧ Q'ᵀ *ᵥ v = 0 := by
  have h5 : Matrix.diagonal d *ᵥ (Qᵀ *ᵥ u) = δ • (Q'ᵀ *ᵥ v) := by
    have := congrArg (fun Z => Zᵀ *ᵥ u) h1
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec] at this
    rw [← this, h4, Matrix.mulVec_smul]
  have h6 : Matrix.diagonal d *ᵥ (Q'ᵀ *ᵥ v) = δ • (Qᵀ *ᵥ u) := by
    have := congrArg (fun Z => Zᵀ *ᵥ v) h2
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
      Matrix.transpose_transpose] at this
    rw [← this, h3, Matrix.mulVec_smul]
  have h7 : ∀ i, d i * (Qᵀ *ᵥ u) i = δ * (Q'ᵀ *ᵥ v) i := fun i => by
    have := congrFun h5 i; rwa [Matrix.mulVec_diagonal] at this
  have h8 : ∀ i, d i * (Q'ᵀ *ᵥ v) i = δ * (Qᵀ *ᵥ u) i := fun i => by
    have := congrFun h6 i; rwa [Matrix.mulVec_diagonal] at this
  constructor
  · ext i
    have : (d i ^ 2 - δ ^ 2) * (Qᵀ *ᵥ u) i = 0 := by linear_combination d i * h7 i + δ * h8 i
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hd i))
  · ext i
    have : (d i ^ 2 - δ ^ 2) * (Q'ᵀ *ᵥ v) i = 0 := by linear_combination d i * h8 i + δ * h7 i
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hd i))

theorem continuous_diagLayers {X : Type*} [TopologicalSpace X] (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ)
    {w : X → Fin k → ℝ} (hw : Continuous w) : Continuous fun x => diagLayers Q fun _ => w x := by
  refine continuous_pi fun l => continuous_pi fun i => continuous_pi fun j => ?_
  have : (fun x => diagLayers Q (fun _ => w x) l i j) = fun x => ∑ a, Q l.succ i a * w x a * Q l.castSucc j a := by
    ext x; exact dec_apply _ _ _ _ _
  rw [this]
  exact continuous_finsetSum _ fun a _ => ((continuous_const.mul ((continuous_apply a).comp hw)).mul continuous_const)

/-- The first perturbation in the proof of Theorem C2: a further singular direction with a small weight.
-/
theorem nearby_deep (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : L < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} {d σ : Fin k → ℝ} (hQ : IsSingularFrame M d Q)
    (hd : ∀ i, 0 < d i) (hσ : ∀ i, 0 < σ i) (hs : ∑ i, σ i ^ (p : ℝ) = 1) (hw : ∀ j, k < h j)
    (hne : M ≠ dec (Q (Fin.last L)) d (Q 0)) :
    ∀ O ∈ 𝓝 (diagLayers Q fun _ => σ), ∃ V₁ ∈ O, (∀ l, V₁ l ≠ 0) ∧
      align p M (diagLayers Q fun _ => σ) < align p M V₁ := by
  have hL0 : 0 < L := by omega
  have hpl : (L : ℝ) < p := by exact_mod_cast hpL
  have hpp : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp)).ne'
  obtain ⟨hQ0, hQ1, hQ2⟩ := hQ
  set M' := M - dec (Q (Fin.last L)) d (Q 0) with hM'
  have hM'0 : M' ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨f1, f2⟩ := frame_sub hQ0 hQ1 hQ2 1 d
  rw [one_smul] at f1 f2
  have hz : (Matrix.diagonal fun i => d i - 1 * d i) = Matrix.diagonal (fun _ : Fin k => (0 : ℝ)) := by simp
  rw [hz] at f1 f2
  obtain ⟨u, v, hu, hv, hMv, hMu⟩ := exists_top_pair hM'0
  set s' := sval M' 0
  have hs' : 0 < s' := (sval_nonneg M' 0).lt_of_ne fun h0 => hM'0 (eq_zero_of_sval h0.symm)
  obtain ⟨g1, g2⟩ := perp_of_singular f1 f2 hMv hMu fun i => by
    rw [zero_pow two_ne_zero]; exact (pow_pos hs' 2).ne
  have hMv' : M *ᵥ v = s' • u := by
    have : M = M' + dec (Q (Fin.last L)) d (Q 0) := by rw [hM']; abel
    rw [this, Matrix.add_mulVec, hMv, dec, ← Matrix.mulVec_mulVec, g2, Matrix.mulVec_zero, add_zero]
  have hMu' : Mᵀ *ᵥ u = s' • v := by
    have : M = M' + dec (Q (Fin.last L)) d (Q 0) := by rw [hM']; abel
    rw [this, Matrix.transpose_add, Matrix.add_mulVec, hMu, dec_transpose, dec, ← Matrix.mulVec_mulVec, g1,
      Matrix.mulVec_zero, add_zero]
  choose n₀ hn₀ hn₀' using fun j => exists_unit_perp (Q j) (hw j)
  have h0 : (0 : Fin (L + 1)) ≠ Fin.last L := fun h0 => by
    have := congrArg Fin.val h0; simp at this; omega
  let n : (j : Fin (L + 1)) → Fin (h j) → ℝ := Function.update (Function.update n₀ 0 v) (Fin.last L) u
  have hn0 : n 0 = v := by simp only [n]; rw [Function.update_of_ne h0, Function.update_self]
  have hnL : n (Fin.last L) = u := by simp only [n]; rw [Function.update_self]
  have hn : ∀ j, n j ⬝ᵥ n j = 1 ∧ (Q j)ᵀ *ᵥ n j = 0 := by
    intro j
    by_cases hj : j = Fin.last L
    · subst hj; rw [hnL]; exact ⟨hu, g1⟩
    by_cases hj0 : j = 0
    · subst hj0; rw [hn0]; exact ⟨hv, g2⟩
    have : n j = n₀ j := by simp only [n]; rw [Function.update_of_ne hj, Function.update_of_ne hj0]
    rw [this]; exact ⟨hn₀ j, hn₀' j⟩
  set Q' : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (k + 1)) ℝ := fun j => ext1 (Q j) (n j) with hQ'
  have hQ'S : IsSingularFrame M (Fin.snoc (α := fun _ => ℝ) d s') Q' := by
    refine ⟨fun j => ext1_orth (hQ0 j) (hn j).1 (hn j).2, ?_, ?_⟩
    · exact mul_ext1 hQ1 (by rw [hn0, hnL]; exact hMv')
    · exact mul_ext1 hQ2 (by rw [hn0, hnL]; exact hMu')
  let w : ℝ → Fin (k + 1) → ℝ := fun δ => Fin.snoc (α := fun _ => ℝ) σ δ
  have hwc : Continuous w := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [w, Fin.snoc_last]; exact continuous_id
    · simp only [w, Fin.snoc_castSucc]; exact continuous_const
  have hw0 : (diagLayers Q' fun _ => w 0) = diagLayers Q fun _ => σ := by
    funext l
    have := dec_ext1 (Q l.succ) (n l.succ) (Q l.castSucc) (n l.castSucc) σ 0
    rw [zero_smul, add_zero] at this
    exact this
  intro O hO
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (diagLayers Q' fun _ => w δ) ∈ O := by
    have h2 := (continuous_diagLayers Q' hwc).tendsto 0
    rw [hw0] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually hO
  set f := ∑ i, d i * σ i ^ L with hf
  have hf0 : 0 ≤ f := Finset.sum_nonneg fun i _ => mul_nonneg (hd i).le (pow_nonneg (hσ i).le _)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), f * δ ^ ((p : ℝ) - L) < s' := by
    have h3 : Tendsto (fun δ : ℝ => f * δ ^ ((p : ℝ) - L)) (𝓝 0) (𝓝 (f * 0 ^ ((p : ℝ) - L))) :=
      ((Real.continuousAt_rpow_const 0 _ (Or.inr (by linarith))).tendsto).const_mul f
    rw [Real.zero_rpow (by linarith), mul_zero] at h3
    exact (h3.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hs')
  obtain ⟨δ, ⟨hδO, hδ⟩, hδ0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ0
  have hwpos : ∀ i, 0 ≤ w δ i := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [w, Fin.snoc_last]; exact hδ0.le
    · simp only [w, Fin.snoc_castSucc]; exact (hσ i).le
  have e1 : ∑ i, w δ i ^ (p : ℝ) = 1 + δ ^ (p : ℝ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last, hs]
  have hδp : 0 < δ ^ (p : ℝ) := Real.rpow_pos_of_pos hδ0 _
  refine ⟨_, hδO, fun l => lay_ne_zero_of_schatten hp0 ?_, ?_⟩
  · rw [schatten_lay_diag hp hQ'S.1 hwpos, e1]
    exact Real.rpow_pos_of_pos (by linarith) _
  · rw [align_diag hL0 hp hQ0 M fun i => (hσ i).le, align_diag hL0 hp hQ'S.1 M hwpos, e1, hs, Real.one_rpow, one_pow,
      div_one]
    simp only [singular_diag ⟨hQ0, hQ1, hQ2⟩, singular_diag hQ'S]
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← hf, ← Real.rpow_natCast ((1 + δ ^ (p : ℝ)) ^ (1 / (p : ℝ))) L, ← Real.rpow_mul (by positivity), lt_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    have h3 : (1 + δ ^ (p : ℝ)) ^ (1 / (p : ℝ) * L) ≤ 1 + δ ^ (p : ℝ) := by
      calc _ ≤ (1 + δ ^ (p : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
            rw [one_div_mul_eq_div, div_le_one hpp]; exact hpl.le)
        _ = _ := Real.rpow_one _
    have h4 : δ ^ (p : ℝ) = δ ^ ((p : ℝ) - L) * δ ^ L := by
      rw [← Real.rpow_natCast δ L, ← Real.rpow_add hδ0]; congr 1; ring
    calc f * (1 + δ ^ (p : ℝ)) ^ (1 / (p : ℝ) * L) ≤ f * (1 + δ ^ (p : ℝ)) := mul_le_mul_of_nonneg_left h3 hf0
      _ = f + (f * δ ^ ((p : ℝ) - L)) * δ ^ L := by rw [h4]; ring
      _ < f + s' * δ ^ L := by
          have := mul_lt_mul_of_pos_right hδ (pow_pos hδ0 L)
          linarith

/-- The second perturbation in the proof of Theorem C2: the `p`-th powers of the weights of two modes are
changed by opposite amounts. -/
theorem nearby_shallow (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hpL : p < L)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} {d σ : Fin k → ℝ} (hQ : IsSingularFrame M d Q)
    (hd : ∀ i, 0 < d i) (hσ : ∀ i, 0 < σ i) (hs : ∑ i, σ i ^ (p : ℝ) = 1) {a b : Fin k} (hab : a ≠ b) :
    ∀ O ∈ 𝓝 (diagLayers Q fun _ => σ), ∃ V₁ ∈ O, (∀ l, V₁ l ≠ 0) ∧
      align p M (diagLayers Q fun _ => σ) < align p M V₁ := by
  have hL0 : 0 < L := by omega
  have hpl : (p : ℝ) < L := by exact_mod_cast hpL
  have hpp : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp)).ne'
  let e : Fin k → ℝ := fun i => if i = a then 1 else if i = b then -1 else 0
  have hea : e a = 1 := by simp [e]
  have heb : e b = -1 := by simp [e, hab.symm]
  have hesum : ∑ i, e i = 0 := by
    have : ∀ i, e i = (if i = a then 1 else 0) + if i = b then -1 else 0 := by
      intro i
      by_cases h1 : i = a
      · subst h1; simp [e, hab]
      · simp [e, h1]
    simp only [this, Finset.sum_add_distrib]; simp
  let m : ℝ → Fin k → ℝ := fun x i => σ i ^ (p : ℝ) + x * e i
  let w : ℝ → Fin k → ℝ := fun x i => m x i ^ (1 / (p : ℝ))
  have hwc : Continuous w := continuous_pi fun i =>
    (continuous_const.add (continuous_id.mul continuous_const)).rpow_const fun _ => Or.inr (by positivity)
  have hw0 : w 0 = σ := by
    funext i
    simp only [w, m, zero_mul, add_zero]
    rw [← Real.rpow_mul (hσ i).le, mul_one_div_cancel hpp.ne', Real.rpow_one]
  intro O hO
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), (diagLayers Q fun _ => w x) ∈ O := by
    have h2 := (continuous_diagLayers Q hwc).tendsto 0
    rw [hw0] at h2
    exact h2.eventually hO
  have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i, 0 < m x i := by
    rw [eventually_all]
    intro i
    have h3 : Tendsto (fun x => m x i) (𝓝 0) (𝓝 (σ i ^ (p : ℝ) + 0 * e i)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    exact h3.eventually (lt_mem_nhds (by simpa using Real.rpow_pos_of_pos (hσ i) _))
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
  have h4 := (h1.and h2).and (hneg.eventually (h1.and h2))
  obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3, hx4⟩, hx0⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hx0 : 0 < x := hx0
  have hsum : ∀ x, (∀ i, 0 < m x i) → ∑ i, w x i ^ (p : ℝ) = 1 := by
    intro x hx
    have : ∀ i, w x i ^ (p : ℝ) = m x i := fun i => by
      rw [← Real.rpow_mul (hx i).le, one_div_mul_cancel hpp.ne', Real.rpow_one]
    simp only [this, m, Finset.sum_add_distrib, hs, ← Finset.mul_sum, hesum, mul_zero, add_zero]
  have hal : ∀ x, (∀ i, 0 < m x i) →
      align p M (diagLayers Q fun _ => w x) = ∑ i, d i * m x i ^ ((L : ℝ) / p) := by
    intro x hx
    rw [align_diag hL0 hp hQ.1 M fun i => (Real.rpow_pos_of_pos (hx i) _).le, hsum x hx, Real.one_rpow, one_pow, div_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singular_diag hQ, ← Real.rpow_natCast, ← Real.rpow_mul (hx i).le]
    congr 2; ring
  have h50 : ∀ i, 0 < m 0 i := fun i => by simpa [m] using Real.rpow_pos_of_pos (hσ i) _
  have hconv := strictConvexOn_rpow (show 1 < (L : ℝ) / p by rwa [one_lt_div hpp])
  have h5 : 2 * ∑ i, d i * m 0 i ^ ((L : ℝ) / p) <
      ∑ i, d i * m x i ^ ((L : ℝ) / p) + ∑ i, d i * m (-x) i ^ ((L : ℝ) / p) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hmid : ∀ i, (1 / 2 : ℝ) • m x i + (1 / 2 : ℝ) • m (-x) i = m 0 i := fun i => by
      simp only [m, smul_eq_mul]; ring
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
    · have := hconv.convexOn.2 (hx2 i).le (hx4 i).le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      rw [hmid] at this
      simp only [smul_eq_mul] at this
      have := mul_le_mul_of_nonneg_left this (hd i).le
      linarith
    · have hne : m x a ≠ m (-x) a := by simp only [m, hea]; intro h0; linarith
      have := hconv.2 (hx2 a).le (hx4 a).le hne (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      rw [hmid] at this
      simp only [smul_eq_mul] at this
      have := mul_lt_mul_of_pos_left this (hd a)
      linarith
  have hfin : ∀ y, (∀ i, 0 < m y i) → ∀ l, (diagLayers Q fun _ => w y) l ≠ 0 := fun y hy l =>
    lay_ne_zero_of_schatten hp0 (by
      rw [schatten_lay_diag hp hQ.1 fun i => (Real.rpow_pos_of_pos (hy i) _).le, hsum y hy, Real.one_rpow]
      exact one_pos)
  have h6 := hal 0 h50
  rw [hw0] at h6
  rw [h6]
  by_cases hlt : ∑ i, d i * m 0 i ^ ((L : ℝ) / p) < ∑ i, d i * m x i ^ ((L : ℝ) / p)
  · exact ⟨_, hx1, hfin x hx2, by rwa [hal x hx2]⟩
  · refine ⟨_, hx3, hfin _ hx4, ?_⟩
    rw [hal _ hx4]
    push Not at hlt
    linarith

/-- A column rotated towards an orthogonal unit vector. -/
def rot1 {m : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) (i₀ : Fin k) (n : Fin m → ℝ) (θ : ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  fun a i => if i = i₀ then Real.cos θ * Q a i + Real.sin θ * n a else Q a i

theorem rot1_orth {m : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ} (i₀ : Fin k) {n : Fin m → ℝ} (hQ : Qᵀ * Q = 1)
    (hn : n ⬝ᵥ n = 1) (hQn : Qᵀ *ᵥ n = 0) (θ : ℝ) : (rot1 Q i₀ n θ)ᵀ * rot1 Q i₀ n θ = 1 := by
  have h0 : ∀ i, ∑ a, Q a i * n a = 0 := fun i => congrFun hQn i
  have h1 : ∀ i j, ∑ a, Q a i * Q a j = (1 : Matrix (Fin k) (Fin k) ℝ) i j := fun i j => by
    rw [← hQ, Matrix.mul_apply]; rfl
  have h2 : ∑ a, n a * n a = 1 := hn
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, rot1]
  by_cases hi : i = i₀ <;> by_cases hj : j = i₀
  · subst hi; subst hj
    simp only [ite_true]
    have : ∀ a, (Real.cos θ * Q a j + Real.sin θ * n a) * (Real.cos θ * Q a j + Real.sin θ * n a) =
        Real.cos θ ^ 2 * (Q a j * Q a j) + 2 * Real.cos θ * Real.sin θ * (Q a j * n a) +
          Real.sin θ ^ 2 * (n a * n a) := fun a => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2, Matrix.one_apply_eq]
    linear_combination Real.sin_sq_add_cos_sq θ
  · subst hi
    simp only [ite_true, ite_eq_right hj]
    have : ∀ a, (Real.cos θ * Q a i + Real.sin θ * n a) * Q a j =
        Real.cos θ * (Q a i * Q a j) + Real.sin θ * (Q a j * n a) := fun a => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1]
    rw [Matrix.one_apply_ne (Ne.symm hj)]; ring
  · subst hj
    simp only [ite_true, ite_eq_right hi]
    have : ∀ a, Q a i * (Real.cos θ * Q a j + Real.sin θ * n a) =
        Real.cos θ * (Q a i * Q a j) + Real.sin θ * (Q a i * n a) := fun a => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1]
    rw [Matrix.one_apply_ne hi]; ring
  · simp only [ite_eq_right hi, ite_eq_right hj, h1]

theorem rot1_zero {m : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) (i₀ : Fin k) (n : Fin m → ℝ) : rot1 Q i₀ n 0 = Q := by
  ext a i; simp [rot1]

theorem rot1_mul_diag {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin k) ℝ}
    {Q' : Matrix (Fin n) (Fin k) ℝ} {d : Fin k → ℝ} (hQ : Qᵀ * Q = 1) (h1 : M * Q' = Q * Matrix.diagonal d)
    {u : Fin m → ℝ} {v : Fin n → ℝ} {δ : ℝ} (hu : u ⬝ᵥ u = 1) (h3 : M *ᵥ v = δ • u) (hQu : Qᵀ *ᵥ u = 0) (i₀ : Fin k)
    (θ : ℝ) (i : Fin k) :
    ((rot1 Q i₀ u θ)ᵀ * M * rot1 Q' i₀ v θ) i i =
      if i = i₀ then Real.cos θ ^ 2 * d i + Real.sin θ ^ 2 * δ else d i := by
  have h0 : ∀ i, ∑ a, Q a i * u a = 0 := fun i => congrFun hQu i
  have hq : ∀ i, ∑ a, Q a i * Q a i = 1 := fun i => by
    have := congrFun (congrFun hQ i) i
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have h2 : ∑ a, u a * u a = 1 := hu
  have hM1 : ∀ a i, ∑ b, M a b * Q' b i = Q a i * d i := fun a i => by
    have := congrFun (congrFun h1 a) i
    rwa [Matrix.mul_apply, Matrix.mul_diagonal] at this
  have hM2 : ∀ a, ∑ b, M a b * v b = δ * u a := fun a => congrFun h3 a
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_apply, rot1]
  by_cases hi : i = i₀
  · simp only [ite_eq_left hi]
    have e1 : ∀ a, ∑ b, M a b * (Real.cos θ * Q' b i + Real.sin θ * v b) =
        Real.cos θ * (Q a i * d i) + Real.sin θ * (δ * u a) := fun a => by
      rw [← hM1, ← hM2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [e1]
    have e2 : ∀ a, (Real.cos θ * Q a i + Real.sin θ * u a) * (Real.cos θ * (Q a i * d i) + Real.sin θ * (δ * u a)) =
        Real.cos θ ^ 2 * d i * (Q a i * Q a i) + Real.cos θ * Real.sin θ * (d i + δ) * (Q a i * u a) +
          Real.sin θ ^ 2 * δ * (u a * u a) := fun a => by ring
    simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum, h0, hq, h2]; ring
  · simp only [ite_eq_right hi, hM1]
    have : ∀ a, Q a i * (Q a i * d i) = d i * (Q a i * Q a i) := fun a => by ring
    simp only [this, ← Finset.mul_sum, hq, mul_one]

/-- The third perturbation in the proof of C2: a matching pair of columns is rotated towards the top pair. -/
theorem nearby_rotate (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} {d σ : Fin k → ℝ} (hQ : IsSingularFrame M d Q)
    (hd : ∀ i, 0 < d i) (hd1 : ∀ i, d i < sval M 0) (hσ : ∀ i, 0 < σ i) (hs : ∑ i, σ i ^ (p : ℝ) = 1) (i₀ : Fin k) :
    ∀ O ∈ 𝓝 (diagLayers Q fun _ => σ), ∃ V₁ ∈ O, (∀ l, V₁ l ≠ 0) ∧
      align p M (diagLayers Q fun _ => σ) < align p M V₁ := by
  have hL0 : 0 < L := by omega
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp)).ne'
  have hM0 : M ≠ 0 := by
    intro h0
    have := (hd i₀).trans (hd1 i₀)
    rw [h0, sval_zero_matrix] at this
    exact lt_irrefl _ this
  obtain ⟨u, v, hu, hv, hMv, hMu⟩ := exists_top_pair hM0
  have hS := sval_nonneg M 0
  obtain ⟨g1, g2⟩ := perp_of_singular hQ.2.1 hQ.2.2 hMv hMu fun i =>
    (pow_lt_pow_left₀ (hd1 i) (hd i).le two_ne_zero).ne
  have h0 : (0 : Fin (L + 1)) ≠ Fin.last L := fun h0 => by
    have := congrArg Fin.val h0; simp at this; omega
  let Q' : ℝ → (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ := fun θ =>
    Function.update (Function.update Q 0 (rot1 (Q 0) i₀ v θ)) (Fin.last L) (rot1 (Q (Fin.last L)) i₀ u θ)
  have hQ0 : ∀ θ, Q' θ 0 = rot1 (Q 0) i₀ v θ := fun θ => by
    simp only [Q']; rw [Function.update_of_ne h0, Function.update_self]
  have hQL : ∀ θ, Q' θ (Fin.last L) = rot1 (Q (Fin.last L)) i₀ u θ := fun θ => by
    simp only [Q']; rw [Function.update_self]
  have hQm : ∀ θ j, j ≠ 0 → j ≠ Fin.last L → Q' θ j = Q j := fun θ j hj0 hj => by
    simp only [Q']; rw [Function.update_of_ne hj, Function.update_of_ne hj0]
  have horth : ∀ θ j, (Q' θ j)ᵀ * Q' θ j = 1 := by
    intro θ j
    by_cases hj : j = Fin.last L
    · subst hj; rw [hQL]; exact rot1_orth i₀ (hQ.1 _) hu g1 θ
    by_cases hj0 : j = 0
    · subst hj0; rw [hQ0]; exact rot1_orth i₀ (hQ.1 _) hv g2 θ
    rw [hQm θ j hj0 hj]; exact hQ.1 j
  have hQz : Q' 0 = Q := by
    funext j
    by_cases hj : j = Fin.last L
    · subst hj; rw [hQL, rot1_zero]
    by_cases hj0 : j = 0
    · subst hj0; rw [hQ0, rot1_zero]
    exact hQm 0 j hj0 hj
  have hcont : ∀ j a i, Continuous fun θ => Q' θ j a i := by
    have hr : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (n : Fin m → ℝ) a i, Continuous fun θ => rot1 A i₀ n θ a i := by
      intro m A n a i
      unfold rot1
      by_cases hi : i = i₀
      · simp only [ite_eq_left hi]; fun_prop
      · simp only [ite_eq_right hi]; fun_prop
    intro j a i
    by_cases hj : j = Fin.last L
    · subst hj; simp only [hQL]; exact hr _ _ _ _
    by_cases hj0 : j = 0
    · subst hj0; simp only [hQ0]; exact hr _ _ _ _
    simp only [hQm _ j hj0 hj]; exact continuous_const
  have hc : Continuous fun θ => diagLayers (Q' θ) fun _ => σ := by
    refine continuous_pi fun l => continuous_pi fun i => continuous_pi fun j => ?_
    have : (fun θ => diagLayers (Q' θ) (fun _ => σ) l i j) =
        fun θ => ∑ a, Q' θ l.succ i a * σ a * Q' θ l.castSucc j a := by
      ext x; exact dec_apply _ _ _ _ _
    rw [this]
    exact continuous_finsetSum _ fun a _ => ((hcont _ _ _).mul continuous_const).mul (hcont _ _ _)
  intro O hO
  have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (diagLayers (Q' θ) fun _ => σ) ∈ O := by
    have h2 := hc.tendsto 0
    rw [hQz] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually hO
  obtain ⟨θ, hθO, hθ⟩ := (h1.and (Ioo_mem_nhdsGT Real.pi_pos)).exists
  have hσ0 := fun i => (hσ i).le
  refine ⟨_, hθO, fun l => lay_ne_zero_of_schatten hp0 ?_, ?_⟩
  · rw [schatten_lay_diag hp (horth θ) hσ0, hs, Real.one_rpow]; exact one_pos
  · rw [align_diag hL0 hp hQ.1 M hσ0, align_diag hL0 hp (horth θ) M hσ0, hs, Real.one_rpow, one_pow, div_one, div_one]
    simp only [singular_diag hQ, hQ0, hQL, rot1_mul_diag (hQ.1 _) hQ.2.1 hu hMv g1]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hσ0 i) _)
      split_ifs
      · have := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (Real.sin θ), hd1 i]
      · exact le_rfl
    · refine mul_lt_mul_of_pos_right ?_ (pow_pos (hσ i₀) _)
      rw [ite_eq_left rfl]
      have := Real.sin_sq_add_cos_sq θ
      have h3 := pow_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) 2
      nlinarith [hd1 i₀]

/-- The three perturbations together. -/
theorem exists_nearby (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) (hr : 0 < r)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) {V₀ : Layers h} (h1 : V₀ ∈ criticalSet p M)
    (h2 : align p M V₀ < jmax L p M) :
    ∀ O ∈ 𝓝 V₀, ∃ V₁ ∈ O, (∀ l, V₁ l ≠ 0) ∧ align p M V₀ < align p M V₁ := by
  have hL0 : 0 < L := by omega
  have hpp : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  obtain ⟨k, σ, Q, hk, hσ, hsum, hWQ, hQ⟩ := critical_diag hL0 hp h1
  have hf := ((mem_criticalSet_iff hL0 (coe_gt hp)).1 h1).1
  have hfa := criticalSet_align hL0 (coe_gt hp) h1
  set f := frob M (net V₀)
  have hd : ∀ i, 0 < f * σ i ^ ((p : ℝ) - L) := fun i => mul_pos hf (Real.rpow_pos_of_pos (hσ i) _)
  obtain ⟨e, he⟩ := frame_index hM hd hQ
  have hkr : k ≤ r := by simpa using Fintype.card_le_of_embedding e
  have hs0 : sval M 0 = s ⟨0, hr⟩ := by rw [hM.sval_eq, dite_eq_left hr]
  rcases lt_trichotomy (L : ℝ≥0) p with hlt | heq | hgt
  · have hpl : (L : ℝ) < p := by exact_mod_cast hlt
    have hpL0 : (p : ℝ) - L ≠ 0 := by linarith
    have hklt : k < r := by
      refine lt_of_le_of_ne hkr fun hkr' => ?_
      subst hkr'
      have hbij : Function.Bijective e := Finite.injective_iff_bijective.1 e.injective
      refine absurd h2 (not_lt.2 (le_of_eq ?_))
      rw [jmax, ite_eq_left hlt, hM.alignMax_eq, hfa]
      rw [← Equiv.sum_comp (Equiv.ofBijective e hbij)]
      have : ∀ i, s (Equiv.ofBijective e hbij i) ^ ((p : ℝ) / (p - L)) = f ^ ((p : ℝ) / (p - L)) * σ i ^ (p : ℝ) := by
        intro i
        rw [Equiv.ofBijective_apply, he, Real.mul_rpow hf.le (Real.rpow_nonneg (hσ i).le _), ← Real.rpow_mul (hσ i).le,
          mul_div_cancel₀ _ hpL0]
      simp only [this, ← Finset.mul_sum, hsum, mul_one]
      rw [← Real.rpow_mul hf.le, div_mul_div_comm, mul_comm, div_self (mul_ne_zero hpL0 hpp.ne'), Real.rpow_one]
    rw [hWQ]
    refine nearby_deep hL hp hlt hQ hd hσ hsum (fun j => hklt.trans_le (hw j)) fun h0 => ?_
    have h3 := hM.rank_eq
    rw [h0, rank_dec (hQ.1 _) (hQ.1 _) fun i => (hd i).ne'] at h3
    omega
  · have hz : (p : ℝ) - L = 0 := by rw [← heq]; simp
    have hjm : jmax L p M = sval M 0 := by rw [jmax, ite_eq_right (not_lt.2 heq.ge)]
    rw [hWQ]
    refine nearby_rotate hL hp hQ hd (fun i => ?_) hσ hsum ⟨0, hk⟩
    rw [hz, Real.rpow_zero, mul_one, ← hfa, ← hjm]; exact h2
  · by_cases hk1 : k = 1
    · subst hk1
      have hσ1 : σ 0 = 1 := by
        rw [Fin.sum_univ_one] at hsum
        exact (Real.rpow_left_inj (hσ 0).le zero_le_one hpp.ne').1 (by rw [hsum, Real.one_rpow])
      have hjm : jmax L p M = sval M 0 := by rw [jmax, ite_eq_right (not_lt.2 hgt.le)]
      rw [hWQ]
      refine nearby_rotate hL hp hQ hd (fun i => ?_) hσ hsum 0
      rw [Subsingleton.elim i 0, hσ1, Real.one_rpow, mul_one, ← hfa, ← hjm]; exact h2
    · rw [hWQ]
      refine nearby_shallow hL hp hgt hQ hd hσ hsum (a := ⟨0, hk⟩) (b := ⟨1, by omega⟩) ?_
      simp [Fin.ext_iff]

end

/-- **Theorem C2, stability.** Let `L ≥ 2`, `1 < p < ∞`, and let all widths be at least `rank M ≥ 1`. The
maximising part of `K` is asymptotically stable for the direction of the early flow. Every other member
`V` of `K` has, in each of its neighbourhoods, weights with nonzero layers and strictly larger `J_p`, and
no solution of the early flow from weights with larger `J_p` converges in direction to `V`. -/
theorem critical_set_stability {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : 1 < p) :
    IsAsymptoticallyStableDirection (h := h) p M (maxCriticalSet p M) ∧
    ∀ V₀ ∈ criticalSet (h := h) p M, V₀ ∉ maxCriticalSet p M →
      (∀ O ∈ 𝓝 V₀, ∃ V₁ ∈ O, (∀ l, V₁ l ≠ 0) ∧ align p M V₀ < align p M V₁) ∧
      ∀ W : ℝ → Layers h, EarlyFlow p M W → align p M V₀ < align p M (W 0) →
        ¬ Tendsto (fun t => t⁻¹ • W t) atTop (𝓝 V₀) := by
  have hL0 : 0 < L := by omega
  have hp1 := coe_gt hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
  refine ⟨isAsymptoticallyStable_max hL hp hr hM hw, fun V₀ h1 h2 => ⟨?_, fun W hW hlt hcon => ?_⟩⟩
  · refine exists_nearby hL hp hr hM hw h1 (lt_of_le_of_ne (align_le_jmax hL0 hp M V₀) fun h3 => h2 ?_)
    rw [maxCriticalSet_eq (h := h) hL hp hr hM hw]
    exact ⟨h1, h3⟩
  · have hG := earlyFlow_iff_gflow.1 hW
    have h3 := ((mem_criticalSet_iff hL0 hp1).1 h1).1
    have h4 : 0 < align p M V₀ := by rwa [criticalSet_align hL0 hp1 h1]
    have h5 : 0 < frob M (net (W 0)) := by
      by_contra h6
      exact absurd (h4.trans hlt) (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h6)
        (Finset.prod_nonneg fun _ _ => schatten_nonneg _ _)))
    have h7 := ((continuousAt_align hp0 h3.ne').tendsto).comp hcon
    have h8 : ∀ᶠ t in atTop, align p M (W 0) ≤ align p M (t⁻¹ • W t) := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [align_smul hL0 hp0 M (inv_pos.2 ht)]
      exact hG.align_le hp1 le_rfl ht.le h5
    exact absurd (ge_of_tendsto h7 h8) (not_le.2 hlt)

end SchattenPDeepLinearCriticalExponents
