/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import SchattenPDeepLinearCriticalExponents.Frames
public import SchattenPDeepLinearCriticalExponents.EarlyMonotone

/-!
# The elements of K

Lemma 4 of the written proof, for `L ≥ 2`, `1 < p < ∞`, a target of rank `r ≥ 1` and widths at least
`r`: the members of the set `K` are the balanced weights that are diagonal in a frame of matching
singular vectors of the target, with the stated positive entries. The case `p = L` is separate.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {k : ℕ}

theorem dec_one_frame {m : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ) :
    dec Q a Q = Q * Matrix.diagonal a * Qᵀ := rfl

theorem diag_mul_inv {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    Matrix.diagonal a * Matrix.diagonal (fun i => (a i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  simp [fun i => mul_inv_cancel₀ (ha i).ne']

/-- The polar decomposition step in the proof of Lemma 4. -/
theorem exists_next_frame {m n : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1) {σ : Fin k → ℝ}
    (hσ : ∀ i, 0 < σ i) {V : Matrix (Fin m) (Fin n) ℝ} (hV : Vᵀ * V = dec X (fun i => σ i ^ 2) X) :
    ∃ Y : Matrix (Fin m) (Fin k) ℝ, Yᵀ * Y = 1 ∧ V = dec Y σ X := by
  set D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i => (σ i)⁻¹ with hD
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  refine ⟨V * X * D, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, hDt]
    calc D * (Xᵀ * Vᵀ) * (V * X * D) = D * (Xᵀ * (Vᵀ * V) * X) * D := by simp only [Matrix.mul_assoc]
      _ = D * Matrix.diagonal (fun i => σ i ^ 2) * D := by
          rw [hV, dec]
          congr 2
          calc Xᵀ * (X * Matrix.diagonal (fun i => σ i ^ 2) * Xᵀ) * X =
                (Xᵀ * X) * Matrix.diagonal (fun i => σ i ^ 2) * (Xᵀ * X) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hX, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := by
          rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          ext i
          have := (hσ i).ne'
          field_simp
  · set Z := V - V * X * Xᵀ with hZ
    have h1 : Zᵀ * Z = 0 := by
      have h2 : V * X * Xᵀ = V * (X * Xᵀ) := Matrix.mul_assoc _ _ _
      have h3 : Z = V * (1 - X * Xᵀ) := by rw [Matrix.mul_sub, Matrix.mul_one, hZ, h2]
      have h4 : (Vᵀ * V) * (1 - X * Xᵀ) = 0 := by
        rw [hV, dec, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc _ Xᵀ, ← Matrix.mul_assoc Xᵀ, hX,
          Matrix.one_mul, sub_self]
      rw [h3, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, h4, Matrix.mul_zero]
    have h2 : Z = 0 := frob_self_eq_zero.1 (by rw [frob, h1, Matrix.trace_zero])
    have h3 : dec (V * X * D) σ X = V * X * Xᵀ := by
      rw [dec, Matrix.mul_assoc _ D, hD, Matrix.diagonal_mul_diagonal]
      simp [fun i => inv_mul_cancel₀ (hσ i).ne']
    rw [h3]
    exact (sub_eq_zero.1 h2)

theorem eq_smul_sfun_sdir_dec {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {U : Matrix (Fin m) (Fin k) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {a : Fin k → ℝ} (hapos : ∀ i, 0 < a i)
    (hK : 0 < k) :
    dec U a V = dnorm p (dec U a V) • sfun (fun x => x ^ ((p : ℝ) - 1)) (sdir p (dec U a V)) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < p - 1 := by linarith
  have hpp : (0 : ℝ) < p := by linarith
  have ha0 : ∀ i, 0 ≤ a i := fun i => (hapos i).le
  set N := ∑ i, a i ^ ((p : ℝ) / (p - 1)) with hN
  have hNpos : 0 < N := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hapos i) _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hd : dnorm p (dec U a V) = N ^ (((p : ℝ) - 1) / p) := by
    rw [dnorm_dec (coe_gt hp) ENNReal.coe_ne_top hU hV ha0]; rfl
  have hs : sdir p (dec U a V) = dec U (fun i => (N ^ (1 / (p : ℝ)))⁻¹ * a i ^ (1 / ((p : ℝ) - 1))) V := by
    rw [sdir_dec hp hU hV ha0, dec_smul]
  rw [hs, sfun_dec hU hV (fun i => by have := hapos i; positivity) (f := fun x : ℝ => x ^ ((p : ℝ) - 1))
    (Real.zero_rpow h2.ne'), hd, ← dec_smul]
  congr 1
  ext i
  have h3 := hapos i
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h3.le, ← Real.rpow_neg hNpos.le,
    ← Real.rpow_mul hNpos.le, ← mul_assoc, ← Real.rpow_add hNpos]
  have e1 : ((p : ℝ) - 1) / p + -(1 / (p : ℝ)) * (p - 1) = 0 := by ring
  have e2 : 1 / ((p : ℝ) - 1) * (p - 1) = 1 := by field_simp
  rw [e1, e2, Real.rpow_zero, one_mul, Real.rpow_one]

/-- Recovers `G` from `Φ_p(G)` together with the dual norm of `G`, for Lemma 4. -/
theorem eq_smul_sfun_sdir {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) :
    G = dnorm p G • sfun (fun x => x ^ ((p : ℝ) - 1)) (sdir p G) := by
  have h1 := eq_smul_sfun_sdir_dec hp (svdU_orth G) (svdV_orth G) (fun i => svdK_pos G i.2) (svdK_pos_of_ne hG)
  rwa [svd_eq] at h1

end

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k : ℕ}

/-- The square matrix between two layers: `(W_L ⋯ W_{j+1})ᵀ M (W_j ⋯ W_1)ᵀ`. -/
def mid (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (j : Fin (L + 1)) :
    Matrix (Fin (h j)) (Fin (h j)) ℝ := (suf W j)ᵀ * M * (pre W j)ᵀ

theorem mid_succ (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    mid M W l.succ = grad M W l * (lay W l)ᵀ := by
  rw [mid, grad, pre_succ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

theorem mid_castSucc (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    mid M W l.castSucc = (lay W l)ᵀ * grad M W l := by
  rw [mid, grad, suf_castSucc, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

theorem critical_grad (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {V : Layers h} (hV : V ∈ criticalSet p M) (l : Fin L) :
    grad M V l = frob M (net V) • sfun (fun x => x ^ ((p : ℝ) - 1)) (lay V l) := by
  have hp1 := coe_gt hp
  obtain ⟨h1, h2⟩ := (mem_criticalSet_iff hL hp1).1 hV
  have hG : grad M V l ≠ 0 := (grad_ne_zero_lay h1.ne' l).1
  have h3 : lay V l = sdir p (grad M V l) :=
    eq_sdir hp1 ENNReal.coe_ne_top hG (h2 l).1 ((h2 l).2.trans (frob_grad_lay M V l).ge)
  have h4 : dnorm p (grad M V l) = frob M (net V) := by
    refine le_antisymm (h2 l).2 ?_
    have := frob_le_dnorm hp1 (grad M V l) (h2 l).1
    rwa [frob_grad_lay] at this
  rw [h3, ← h4]
  exact eq_smul_sfun_sdir hp hG

/-- What the induction over the layers carries: `X` has orthonormal columns, and `mid M V j = f X diag(σ
^ p) Xᵀ`. -/
def GoodFrame (p : ℝ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (V : Layers h) (f : ℝ) (σ : Fin k → ℝ)
    (j : Fin (L + 1)) (X : Matrix (Fin (h j)) (Fin k) ℝ) : Prop :=
  Xᵀ * X = 1 ∧ mid M V j = f • dec X (fun i => σ i ^ p) X

theorem critical_step (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {V : Layers h} (hV : V ∈ criticalSet p M) {σ : Fin k → ℝ} (hσ : ∀ i, 0 < σ i) (l : Fin L)
    (X : Matrix (Fin (h l.castSucc)) (Fin k) ℝ) (hX : GoodFrame p M V (frob M (net V)) σ l.castSucc X) :
    ∃ Y : Matrix (Fin (h l.succ)) (Fin k) ℝ, GoodFrame p M V (frob M (net V)) σ l.succ Y ∧
      lay V l = dec Y σ X := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hpp : (0 : ℝ) < p := by linarith
  have h2 : (0 : ℝ) < p - 1 := by linarith
  have hf := ((mem_criticalSet_iff hL (coe_gt hp)).1 hV).1
  have hG := critical_grad hL hp hV l
  set f := frob M (net V)
  obtain ⟨hX1, hX2⟩ := hX
  set B := lay V l with hB
  have hBe := svd_eq B
  have hU := svdU_orth B
  have hVV := svdV_orth B
  have hb0 : ∀ i : Fin (svdK B), 0 ≤ sval B i := fun i => sval_nonneg _ _
  have hz : (0 : ℝ) ^ ((p : ℝ) - 1) = 0 := Real.zero_rpow h2.ne'
  have hmul : ∀ x : ℝ, 0 ≤ x → x * x ^ ((p : ℝ) - 1) = x ^ (p : ℝ) := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · rw [hz, Real.zero_rpow hpp.ne', mul_zero]
    · rw [Real.rpow_sub_one hx.ne']; field_simp
  have h3 : mid M V l.castSucc = f • dec (svdV B) (fun i : Fin (svdK B) => sval B i ^ (p : ℝ)) (svdV B) := by
    rw [mid_castSucc, hG, Matrix.mul_smul]
    congr 1
    change Bᵀ * dec (svdU B) (fun i : Fin (svdK B) => sval B i ^ ((p : ℝ) - 1)) (svdV B) = _
    conv_lhs => rw [show Bᵀ = dec (svdV B) (fun i : Fin (svdK B) => sval B i) (svdU B) by
      rw [← dec_transpose, hBe]]
    rw [dec_mul_dec hU]
    simp only [hmul _ (hb0 _)]
  have h4 : dec X (fun i => σ i ^ (p : ℝ)) X =
      dec (svdV B) (fun i : Fin (svdK B) => sval B i ^ (p : ℝ)) (svdV B) := by
    have := hX2.symm.trans h3
    exact smul_right_injective _ hf.ne' this
  have h5 := (Coupled.mk hX1 hX1 hVV hVV).dec_eq (fun i => by have := hσ i; positivity)
    (fun j => Real.rpow_nonneg (hb0 j) _) h4 (fun x => x ^ (2 / (p : ℝ))) (Real.zero_rpow (by positivity))
  have e : ∀ x : ℝ, 0 ≤ x → (x ^ (p : ℝ)) ^ (2 / (p : ℝ)) = x ^ 2 := by
    intro x hx
    rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hpp.ne', Real.rpow_two]
  simp only [e _ (hσ _).le, e _ (hb0 _)] at h5
  have h6 : Bᵀ * B = dec X (fun i => σ i ^ 2) X := by
    rw [h5]
    conv_lhs => rw [← hBe]
    rw [dec_transpose, dec_mul_dec hU]
    simp only [sq]
  obtain ⟨Y, hY1, hY2⟩ := exists_next_frame hX1 hσ h6
  refine ⟨Y, ⟨hY1, ?_⟩, hY2⟩
  rw [mid_succ, hG, ← hB, hY2, sfun_dec hY1 hX1 (fun i => (hσ i).le) hz, dec_transpose, Matrix.smul_mul,
    dec_mul_dec hX1]
  congr 2
  ext i
  rw [mul_comm]; exact hmul _ (hσ i).le

/-- The first half of Lemma 4. -/
theorem critical_diag (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {V : Layers h} (hV : V ∈ criticalSet p M) :
    ∃ (k : ℕ) (σ : Fin k → ℝ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ), 0 < k ∧ (∀ i, 0 < σ i) ∧
      ∑ i, σ i ^ (p : ℝ) = 1 ∧ V = diagLayers Q (fun _ => σ) ∧
      IsSingularFrame M (fun i => frob M (net V) * σ i ^ ((p : ℝ) - L)) Q := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hpp : (0 : ℝ) < p := by linarith
  have hf := ((mem_criticalSet_iff hL (coe_gt hp)).1 hV).1
  have hbase : ∀ j : Fin (L + 1), j = (⟨0, hL⟩ : Fin L).castSucc → ∃ (k : ℕ) (σ : Fin k → ℝ)
      (X : Matrix (Fin (h j)) (Fin k) ℝ), 0 < k ∧ (∀ i, 0 < σ i) ∧ ∑ i, σ i ^ (p : ℝ) = 1 ∧
        GoodFrame p M V (frob M (net V)) σ j X := by
    rintro _ rfl
    set B := lay V ⟨0, hL⟩ with hB
    have hB0 : B ≠ 0 := (grad_ne_zero_lay hf.ne' _).2
    refine ⟨svdK B, fun i => sval B i, svdV B, svdK_pos_of_ne hB0, fun i => svdK_pos B i.2, ?_, svdV_orth B, ?_⟩
    · have h2 := criticalSet_schatten hL (coe_gt hp) hV ⟨0, hL⟩
      have h3 := schatten_rpow (p := p) (by exact_mod_cast hpp.ne') ENNReal.coe_ne_top B
      rw [hB, h2, Real.one_rpow] at h3
      rw [h3]
      exact (sum_sval_svd B (f := fun x => x ^ (p : ℝ)) (Real.zero_rpow hpp.ne')).symm
    · rw [mid_castSucc, critical_grad hL hp hV, Matrix.mul_smul]
      congr 1
      change Bᵀ * dec (svdU B) (fun i : Fin (svdK B) => sval B i ^ ((p : ℝ) - 1)) (svdV B) = _
      conv_lhs => rw [show Bᵀ = dec (svdV B) (fun i : Fin (svdK B) => sval B i) (svdU B) by
        rw [← dec_transpose, svd_eq]]
      rw [dec_mul_dec (svdU_orth B)]
      congr 1
      ext i
      have := svdK_pos B i.2
      rw [Real.rpow_sub_one this.ne']; field_simp
  obtain ⟨k, σ, X, hk, hσ, hs, hX⟩ := hbase 0 rfl
  let Q' : (j : Fin (L + 1)) → {X : Matrix (Fin (h j)) (Fin k) ℝ // GoodFrame p M V (frob M (net V)) σ j X} :=
    Fin.induction (motive := fun j => {X : Matrix (Fin (h j)) (Fin k) ℝ //
      GoodFrame p M V (frob M (net V)) σ j X}) ⟨X, hX⟩
      (fun l Y => ⟨(critical_step hL hp hV hσ l Y.1 Y.2).choose, (critical_step hL hp hV hσ l Y.1 Y.2).choose_spec.1⟩)
  have hQs : ∀ l : Fin L, lay V l = dec (Q' l.succ).1 σ (Q' l.castSucc).1 := fun l =>
    (critical_step hL hp hV hσ l (Q' l.castSucc).1 (Q' l.castSucc).2).choose_spec.2
  set Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ := fun j => (Q' j).1 with hQd
  have hQ : ∀ j, (Q j)ᵀ * Q j = 1 := fun j => (Q' j).2.1
  have hVQ : V = diagLayers Q (fun _ => σ) := by
    funext l
    exact hQs l
  refine ⟨k, σ, Q, hk, hσ, hs, hVQ, hQ, ?_⟩
  have hnet : net V = dec (Q (Fin.last L)) (fun i => σ i ^ L) (Q 0) := by
    conv_lhs => rw [hVQ]
    rw [net_diag hL hQ]; simp
  have hm0 := (Q' 0).2.2
  have hmL := (Q' (Fin.last L)).2.2
  have hsplit : Matrix.diagonal (fun i => σ i ^ (p : ℝ)) =
      Matrix.diagonal (fun i => σ i ^ ((p : ℝ) - L)) * Matrix.diagonal (fun i => σ i ^ L) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rw [← Real.rpow_natCast, ← Real.rpow_add (hσ i)]; congr 1; ring
  have hfd : Matrix.diagonal (fun i => frob M (net V) * σ i ^ ((p : ℝ) - L)) =
      frob M (net V) • Matrix.diagonal (fun i => σ i ^ ((p : ℝ) - L)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hcancel : Matrix.diagonal (fun i => σ i ^ L) * Matrix.diagonal (fun i => (σ i ^ L)⁻¹) = 1 :=
    diag_mul_inv fun i => pow_pos (hσ i) L
  have hcomm : ∀ a b : Fin k → ℝ, Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal b * Matrix.diagonal a :=
    fun a b => by rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; simp only [mul_comm]
  set F := frob M (net V)
  constructor
  · -- from the last layer
    have h2 : M * (net V)ᵀ = F • dec (Q (Fin.last L)) (fun i => σ i ^ (p : ℝ)) (Q (Fin.last L)) := by
      have h3 : mid M V (Fin.last L) = M * (net V)ᵀ := by
        rw [mid, suf_last, Matrix.transpose_one, Matrix.one_mul, net_eq_pre]
      rw [← h3]; exact hmL
    have h4 := congrArg (fun Z => Z * Q (Fin.last L)) h2
    simp only [hnet, dec_transpose] at h4
    rw [Matrix.mul_assoc, dec_mul_frame (hQ _), Matrix.smul_mul, dec_mul_frame (hQ _), hsplit] at h4
    have h5 := congrArg (fun Z => Z * Matrix.diagonal (fun i => (σ i ^ L)⁻¹)) h4
    simp only [Matrix.mul_assoc, Matrix.smul_mul, hcancel, Matrix.mul_one] at h5
    rw [hfd, h5, Matrix.mul_smul]
  · have h2 : (net V)ᵀ * M = F • dec (Q 0) (fun i => σ i ^ (p : ℝ)) (Q 0) := by
      have h3 : mid M V 0 = (net V)ᵀ * M := by
        rw [mid, pre_zero, Matrix.transpose_one, Matrix.mul_one, net_eq_suf]
      rw [← h3]; exact hm0
    have h2' := congrArg Matrix.transpose h2
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul, dec_transpose] at h2'
    have h4 := congrArg (fun Z => Z * Q 0) h2'
    simp only [hnet] at h4
    rw [Matrix.mul_assoc, dec_mul_frame (hQ _), Matrix.smul_mul, dec_mul_frame (hQ _), hsplit] at h4
    have h5 := congrArg (fun Z => Z * Matrix.diagonal (fun i => (σ i ^ L)⁻¹)) h4
    simp only [Matrix.mul_assoc, Matrix.smul_mul, hcancel, Matrix.mul_one] at h5
    rw [hfd, h5, Matrix.mul_smul]

/-- The converse half of Lemma 4, with the value of the alignment. -/
theorem diag_critical (hL : 2 ≤ L) {p : ℝ≥0} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} {σ : Fin k → ℝ} (hσ : ∀ i, 0 < σ i)
    (hs : ∑ i, σ i ^ (p : ℝ) = 1) {f : ℝ} (hf : 0 < f)
    (hQ : IsSingularFrame M (fun i => f * σ i ^ ((p : ℝ) - L)) Q) :
    diagLayers Q (fun _ => σ) ∈ criticalSet p M ∧ align p M (diagLayers Q fun _ => σ) = f := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hpp : (0 : ℝ) < p := by linarith
  have h2 : (0 : ℝ) < p - 1 := by linarith
  have hL0 : 0 < L := by omega
  have hfr : frob M (net (diagLayers Q fun _ => σ)) = f := by
    rw [frob_net_diag hL0 hQ.1 hQ.2.2]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc _ = ∑ i, f * σ i ^ (p : ℝ) := Finset.sum_congr rfl fun i _ => by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (hσ i)]; congr 2; ring
      _ = _ := by rw [← Finset.mul_sum, hs, mul_one]
  have hmem : diagLayers Q (fun _ => σ) ∈ criticalSet p M := by
    refine (mem_criticalSet_iff hL0 (coe_gt hp)).2 ⟨by rwa [hfr], fun l => ⟨?_, ?_⟩⟩
    · rw [lay_diagLayers, schatten_dec (by exact_mod_cast hpp.ne') ENNReal.coe_ne_top (hQ.1 _) (hQ.1 _)
        fun i => (hσ i).le]
      change (∑ i, σ i ^ (p : ℝ)) ^ _ ≤ _
      rw [hs, Real.one_rpow]
    · rw [grad_diag hL hQ.1 hQ.2.1 hQ.2.2, hfr]
      have e : (fun i => f * σ i ^ ((p : ℝ) - L) * ∏ j ∈ Finset.univ.erase l, σ i) =
          fun i => f * σ i ^ ((p : ℝ) - 1) := by
        ext i
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin,
          mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (hσ i), Nat.cast_sub (by omega : 1 ≤ L)]
        congr 2; push_cast; ring
      rw [e, dec_smul, dnorm_smul (coe_gt hp) hf.le, dnorm_dec (coe_gt hp) ENNReal.coe_ne_top (hQ.1 _) (hQ.1 _)
        fun i => Real.rpow_nonneg (hσ i).le _]
      change f * (∑ i, (σ i ^ ((p : ℝ) - 1)) ^ ((p : ℝ) / (p - 1))) ^ (((p : ℝ) - 1) / p) ≤ f
      have e2 : ∀ i, (σ i ^ ((p : ℝ) - 1)) ^ ((p : ℝ) / (p - 1)) = σ i ^ (p : ℝ) := fun i => by
        rw [← Real.rpow_mul (hσ i).le, mul_div_cancel₀ _ h2.ne']
      simp only [e2, hs, Real.one_rpow, mul_one, le_refl]
  exact ⟨hmem, by rw [criticalSet_align hL0 (coe_gt hp) hmem, hfr]⟩

/-- Matches the entries in Lemma 4 with singular values of the target. The choice of the indices uses
Hall's marriage theorem. -/
theorem frame_index {r : ℕ} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {d : Fin k → ℝ} (hd : ∀ i, 0 < d i)
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M d Q) :
    ∃ e : Fin k ↪ Fin r, ∀ i, s (e i) = d i := by
  classical
  obtain ⟨hU, hV, hs, hpos, hMe⟩ := hM
  obtain ⟨hQ0, hQ1, hQ2⟩ := hQ
  have hMd : M = dec U s V := hMe
  set C : Matrix (Fin r) (Fin k) ℝ := Vᵀ * Q 0 with hC
  have h1 : V * Matrix.diagonal (fun i => s i ^ 2) * C = Q 0 * Matrix.diagonal (fun i => d i ^ 2) := by
    have h2 : Mᵀ * (M * Q 0) = Q 0 * Matrix.diagonal (fun i => d i ^ 2) := by
      rw [hQ1, ← Matrix.mul_assoc, hQ2, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      simp only [sq]
    rw [← h2, ← Matrix.mul_assoc Mᵀ, hMd, dec_transpose, dec_mul_dec hU, dec, hC]
    simp only [Matrix.mul_assoc, sq]
  have h2 : Matrix.diagonal (fun i => s i ^ 2) * C = C * Matrix.diagonal (fun i => d i ^ 2) := by
    have h3 := congrArg (fun Z => Vᵀ * Z) h1
    simp only [← Matrix.mul_assoc] at h3
    rwa [hV, Matrix.one_mul] at h3
  have hent : ∀ a i, C a i ≠ 0 → s a = d i := by
    intro a i hne
    have h3 := congrFun (congrFun h2 a) i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h3
    exact (pow_left_inj₀ (hpos a).le (hd i).le two_ne_zero).1 (mul_left_cancel₀ hne h3)
  have hrange : V * C = Q 0 := by
    have h3 : Q 0 = V * (Matrix.diagonal (fun i => s i ^ 2) * C * Matrix.diagonal (fun i => (d i ^ 2)⁻¹)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, diag_mul_inv fun i => pow_pos (hd i) 2,
        Matrix.mul_one]
    calc V * C = V * (Vᵀ * Q 0) := rfl
      _ = V * (Vᵀ * (V * (Matrix.diagonal (fun i => s i ^ 2) * C * Matrix.diagonal (fun i => (d i ^ 2)⁻¹)))) := by
          rw [← h3]
      _ = _ := by rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, ← h3]
  have hrow : ∀ a, ∑ i, C a i ^ 2 ≤ 1 := fun a => overlap_row hV (hQ0 0) a
  clear_value C
  have hCC : Cᵀ * C = 1 := by
    calc Cᵀ * C = Cᵀ * (Vᵀ * V) * C := by rw [hV, Matrix.mul_one]
      _ = (V * C)ᵀ * (V * C) := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc Cᵀ (Vᵀ * V) C, Matrix.mul_assoc Vᵀ V C,
            Matrix.mul_assoc Cᵀ Vᵀ (V * C)]
      _ = _ := by rw [hrange, hQ0]
  have hcol : ∀ i, ∑ a, C a i ^ 2 = 1 := by
    intro i
    have := congrFun (congrFun hCC i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_apply, sq]
  set t : Fin k → Finset (Fin r) := fun i => Finset.univ.filter fun a => C a i ≠ 0 with ht
  obtain ⟨e, he, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun A => by
    have h3 : (A.card : ℝ) ≤ ((A.biUnion t).card : ℝ) := by
      calc (A.card : ℝ) = ∑ i ∈ A, ∑ a, C a i ^ 2 := by simp [hcol]
        _ = ∑ i ∈ A, ∑ a ∈ A.biUnion t, C a i ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
            by_contra hne
            exact ha (Finset.mem_biUnion.2 ⟨i, hi, by
              rw [ht, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, fun h0 => hne (by rw [h0]; ring)⟩⟩)
        _ = ∑ a ∈ A.biUnion t, ∑ i ∈ A, C a i ^ 2 := Finset.sum_comm
        _ ≤ ∑ a ∈ A.biUnion t, (1 : ℝ) := Finset.sum_le_sum fun a _ =>
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => sq_nonneg _).trans (hrow a)
        _ = _ := by simp
    exact_mod_cast h3
  refine ⟨⟨e, he⟩, fun i => hent _ _ ?_⟩
  exact (Finset.mem_filter.1 (hmem i)).2

/-- The weights of the members of `K` for `p ≠ L`, from the singular values. -/
theorem critical_weights {p L' : ℝ} (hp : 0 < p) (hpL : p ≠ L') {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) (hk : 0 < k) :
    let N := (∑ j, d j ^ (p / (p - L'))) ^ (1 / p)
    0 < N ∧ (∀ i, 0 < d i ^ (1 / (p - L')) / N) ∧ ∑ i, (d i ^ (1 / (p - L')) / N) ^ p = 1 ∧
      (∑ j, d j ^ (p / (p - L'))) ^ ((p - L') / p) = N ^ (p - L') ∧
      ∀ i, d i = N ^ (p - L') * (d i ^ (1 / (p - L')) / N) ^ (p - L') := by
  intro N
  have h0 : p - L' ≠ 0 := sub_ne_zero.2 hpL
  have hS : 0 < ∑ j, d j ^ (p / (p - L')) :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hd i) _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hN : 0 < N := Real.rpow_pos_of_pos hS _
  have hNp : N ^ p = ∑ j, d j ^ (p / (p - L')) := by
    rw [← Real.rpow_mul hS.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨hN, fun i => div_pos (Real.rpow_pos_of_pos (hd i) _) hN, ?_, ?_, fun i => ?_⟩
  · have : ∀ i, (d i ^ (1 / (p - L')) / N) ^ p = d i ^ (p / (p - L')) / ∑ j, d j ^ (p / (p - L')) := fun i => by
      rw [Real.div_rpow (Real.rpow_nonneg (hd i).le _) hN.le, hNp, ← Real.rpow_mul (hd i).le]
      congr 2; ring
    simp only [this, ← Finset.sum_div, div_self hS.ne']
  · rw [← Real.rpow_mul hS.le]; congr 1; ring
  · rw [← Real.mul_rpow hN.le (div_pos (Real.rpow_pos_of_pos (hd i) _) hN).le, mul_div_cancel₀ _ hN.ne',
      ← Real.rpow_mul (hd i).le, one_div_mul_cancel h0, Real.rpow_one]

end

/-- **Theorem C1, the elements of `K` for `p ≠ L`.** Let `L ≥ 2`, `1 < p < ∞`, `p ≠ L`, and let all
widths be at least `r = rank M ≥ 1`. The members of `K` are exactly the weights `V_l = U_l Σ U_{l-1}ᵀ`
built from `k` singular directions of `M`, `1 ≤ k ≤ r`: every `U_l` has `k` orthonormal columns, the
columns of `U_0` and `U_L` are matching right and left singular vectors for the singular values `s_i`, `i
∈ I`, of an index set `I` of size `k`, and `Σ_i = s_i ^ (1/(p-L)) / (∑_I s_j ^ (p/(p-L))) ^ (1/p)`. At
such weights `J_p = (∑_I s_i ^ (p/(p-L))) ^ ((p-L)/p)`. The set `I` is the range of the injective map
`e`. -/
theorem critical_set_description {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : 1 < p) (hpL : p ≠ L) :
    (∀ W : Layers h, W ∈ criticalSet p M ↔
      ∃ (k : ℕ) (e : Fin k ↪ Fin r) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ),
        1 ≤ k ∧ k ≤ r ∧ IsSingularFrame M (fun i => s (e i)) Q ∧
        W = diagLayers Q (fun _ i => s (e i) ^ (1 / ((p : ℝ) - L)) /
          (∑ j, s (e j) ^ ((p : ℝ) / (p - L))) ^ (1 / (p : ℝ)))) ∧
    ∀ (k : ℕ) (e : Fin k ↪ Fin r) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ),
      1 ≤ k → IsSingularFrame M (fun i => s (e i)) Q →
        align p M (diagLayers Q (fun _ i => s (e i) ^ (1 / ((p : ℝ) - L)) /
            (∑ j, s (e j) ^ ((p : ℝ) / (p - L))) ^ (1 / (p : ℝ)))) =
          (∑ i, s (e i) ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p) := by
  have hL0 : 0 < L := by omega
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hpp : (0 : ℝ) < p := by linarith
  have hpL' : (p : ℝ) ≠ L := by exact_mod_cast hpL
  have key : ∀ (k : ℕ) (e : Fin k ↪ Fin r) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ),
      1 ≤ k → IsSingularFrame M (fun i => s (e i)) Q →
        diagLayers Q (fun _ i => s (e i) ^ (1 / ((p : ℝ) - L)) /
            (∑ j, s (e j) ^ ((p : ℝ) / (p - L))) ^ (1 / (p : ℝ))) ∈ criticalSet p M ∧
        align p M (diagLayers Q (fun _ i => s (e i) ^ (1 / ((p : ℝ) - L)) /
            (∑ j, s (e j) ^ ((p : ℝ) / (p - L))) ^ (1 / (p : ℝ)))) =
          (∑ i, s (e i) ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p) := by
    intro k e Q hk hQ
    obtain ⟨hN, h2, h3, h4, h5⟩ := critical_weights hpp hpL' (d := fun i => s (e i)) (fun i => hM.2.2.2.1 _) hk
    rw [h4]
    refine diag_critical hL hp h2 h3 (Real.rpow_pos_of_pos hN _) ?_
    have : (fun i => s (e i)) = _ := funext h5
    rw [this] at hQ
    exact hQ
  refine ⟨fun W => ⟨fun hW => ?_, ?_⟩, fun k e Q hk hQ => (key k e Q hk hQ).2⟩
  · obtain ⟨k, σ, Q, hk, hσ, hs, hWQ, hQ⟩ := critical_diag hL0 hp hW
    have hf := ((mem_criticalSet_iff hL0 (coe_gt hp)).1 hW).1
    set f := frob M (net W)
    have hd : ∀ i, 0 < f * σ i ^ ((p : ℝ) - L) := fun i => mul_pos hf (Real.rpow_pos_of_pos (hσ i) _)
    obtain ⟨e, he⟩ := frame_index hM hd hQ
    refine ⟨k, e, Q, hk, by simpa using Fintype.card_le_of_embedding e, ?_, ?_⟩
    · simp only [he]; exact hQ
    · rw [hWQ]
      congr 1
      funext _ i
      simp only [he]
      have hpL0 : (p : ℝ) - L ≠ 0 := sub_ne_zero.2 hpL'
      have e1 : ∀ i, (f * σ i ^ ((p : ℝ) - L)) ^ ((p : ℝ) / (p - L)) = f ^ ((p : ℝ) / (p - L)) * σ i ^ (p : ℝ) :=
        fun i => by
          rw [Real.mul_rpow hf.le (Real.rpow_nonneg (hσ i).le _), ← Real.rpow_mul (hσ i).le,
            mul_div_cancel₀ _ hpL0]
      simp only [e1, ← Finset.mul_sum, hs, mul_one]
      rw [Real.mul_rpow hf.le (Real.rpow_nonneg (hσ i).le _), ← Real.rpow_mul (hσ i).le, mul_one_div_cancel hpL0,
        Real.rpow_one, ← Real.rpow_mul hf.le]
      have e2 : (p : ℝ) / (p - L) * (1 / p) = 1 / (p - L) := by field_simp
      rw [e2, mul_comm, mul_div_assoc, div_self (Real.rpow_pos_of_pos hf _).ne', mul_one]
  · rintro ⟨k, e, Q, hk, -, hQ, rfl⟩
    exact (key k e Q hk hQ).1

/-- **Theorem C1, the elements of `K` for `p = L`.** Let `p = L ≥ 2`, and let all widths be at least `r =
rank M ≥ 1`. The members of `K` are exactly the weights `V_l = U_l Σ U_{l-1}ᵀ` for which every `U_l` has
`k` orthonormal columns, `1 ≤ k ≤ r`, the columns of `U_0` and `U_L` are matching right and left singular
vectors of `M` for one and the same positive singular value `s_i`, and `Σ` is any diagonal matrix with
positive entries and `‖Σ‖_p = 1`. At such weights `J_p = s_i`. -/
theorem critical_set_description_at_depth {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hpL : p = L) :
    (∀ W : Layers h, W ∈ criticalSet p M ↔
      ∃ (k : ℕ) (i : Fin r) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (σ : Fin k → ℝ),
        1 ≤ k ∧ k ≤ r ∧ IsSingularFrame M (fun _ => s i) Q ∧ (∀ j, 0 < σ j) ∧
        ∑ j, σ j ^ (p : ℝ) = 1 ∧ W = diagLayers Q (fun _ => σ)) ∧
    ∀ (k : ℕ) (i : Fin r) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (σ : Fin k → ℝ),
      IsSingularFrame M (fun _ => s i) Q → (∀ j, 0 < σ j) → ∑ j, σ j ^ (p : ℝ) = 1 →
        align p M (diagLayers Q (fun _ => σ)) = s i := by
  have hL0 : 0 < L := by omega
  have hp : 1 < p := by rw [hpL]; exact_mod_cast (by omega : 1 < L)
  have hpL' : (p : ℝ) - L = 0 := by rw [hpL]; simp
  have key : ∀ (k : ℕ) (i : Fin r) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (σ : Fin k → ℝ),
      IsSingularFrame M (fun _ => s i) Q → (∀ j, 0 < σ j) → ∑ j, σ j ^ (p : ℝ) = 1 →
        diagLayers Q (fun _ => σ) ∈ criticalSet p M ∧ align p M (diagLayers Q (fun _ => σ)) = s i := by
    intro k i Q σ hQ hσ hs
    refine diag_critical hL hp hσ hs (hM.2.2.2.1 i) ?_
    simpa only [hpL', Real.rpow_zero, mul_one] using hQ
  refine ⟨fun W => ⟨fun hW => ?_, ?_⟩, fun k i Q σ hQ hσ hs => (key k i Q σ hQ hσ hs).2⟩
  · obtain ⟨k, σ, Q, hk, hσ, hs, hWQ, hQ⟩ := critical_diag hL0 hp hW
    have hf := ((mem_criticalSet_iff hL0 (coe_gt hp)).1 hW).1
    simp only [hpL', Real.rpow_zero, mul_one] at hQ
    obtain ⟨e, he⟩ := frame_index hM (fun _ => hf) hQ
    refine ⟨k, e ⟨0, hk⟩, Q, σ, hk, by simpa using Fintype.card_le_of_embedding e, ?_, hσ, hs, hWQ⟩
    rw [he]; exact hQ
  · rintro ⟨k, i, Q, σ, -, -, hQ, hσ, hs, rfl⟩
    exact (key k i Q σ hQ hσ hs).1

end SchattenPDeepLinearCriticalExponents
