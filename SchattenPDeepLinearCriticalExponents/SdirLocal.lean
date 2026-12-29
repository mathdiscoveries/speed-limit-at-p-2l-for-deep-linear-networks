/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.PowerLocal
public import SchattenPDeepLinearCriticalExponents.SpeedLimit
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The steepest direction near a gradient with a spectral gap

The estimates of parts (0), (a), (b) and (c) of Lemma 9 of the written proof for the normalised
steepest direction with exponent `p ≥ 2`, near a matrix `Q diag(γ) Q'ᵀ` with orthonormal columns and
positive `γ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

variable {m n r : ℕ}

theorem frob_le_nF (A B : Matrix (Fin m) (Fin n) ℝ) : frob A B ≤ nF A * nF B := by
  rw [nF, nF, ← Real.sqrt_mul (frob_self_nonneg A)]
  refine Real.le_sqrt_of_sq_le ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n)) (fun k => A k.1 k.2) (fun k => B k.1 k.2)
  simp only [frob_eq_sum]
  simpa only [Fintype.sum_prod_type, sq] using h

theorem nF_le_schatten {p : ℝ≥0∞} (hp : p ≠ 0) (A : Matrix (Fin m) (Fin n) ℝ) :
    nF A ≤ √(m * n * n) * schatten p A := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (schatten_nonneg _ _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), frob_eq_sum]
  calc ∑ i, ∑ j, A i j * A i j ≤ ∑ _i : Fin m, ∑ _j : Fin n, (√n * schatten p A) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le hp A i j) 2
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

theorem dnorm_le_nF {p : ℝ≥0∞} (hp : 1 < p) (A : Matrix (Fin m) (Fin n) ℝ) : dnorm p A ≤ √(m * n * n) * nF A := by
  obtain ⟨h1, h2⟩ := sdir_spec hp A
  have h3 := frob_le_nF A (sdir p A)
  have h4 := nF_le_schatten (zero_lt_one.trans hp).ne' (sdir p A)
  rw [h2] at h3
  refine h3.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (h4.trans ?_) (nF_nonneg _)
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1

theorem abs_dnorm_sub_le {p : ℝ≥0∞} (hp : 1 < p) (A B : Matrix (Fin m) (Fin n) ℝ) :
    |dnorm p A - dnorm p B| ≤ √(m * n * n) * nF (A - B) := by
  have h1 : ∀ A B : Matrix (Fin m) (Fin n) ℝ, dnorm p A - dnorm p B ≤ √(m * n * n) * nF (A - B) := fun A B => by
    have := dnorm_add_le hp (A - B) B
    rw [sub_add_cancel] at this
    linarith [dnorm_le_nF hp (A - B)]
  rw [abs_le]
  constructor
  · have := h1 B A
    rw [nF_sub_comm] at this
    linarith
  · exact h1 A B

/-- Splits `Φ_p` into the power and the normalising factor. -/
theorem sdir_eq {p : ℝ≥0} (hp : 1 < p) (G : Matrix (Fin m) (Fin n) ℝ) :
    sdir p G = (dnorm p G ^ (1 / ((p : ℝ) - 1)))⁻¹ • sfun (fun x => x ^ (1 / ((p : ℝ) - 1))) G := by
  have hp1 : (0 : ℝ) < p - 1 := sub_pos.2 (by exact_mod_cast hp)
  have hp0 : (0 : ℝ) < p := by linarith
  have hS : 0 ≤ ∑ i : Fin n, sval G i ^ ((p : ℝ) / (p - 1)) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sval_nonneg G i) _
  rw [sdir, ite_eq_right ENNReal.coe_ne_top, dnorm, ite_eq_right ENNReal.coe_ne_top, ENNReal.coe_toReal,
    ← Real.rpow_mul hS]
  congr 3
  field_simp

theorem exists_quarter (hr : 0 < r) {γ : Fin r → ℝ} (hγ : ∀ i, 0 < γ i) : ∃ μ > 0, ∀ i, 4 * μ ≤ γ i := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_min γ
  exact ⟨γ j / 4, by linarith [hγ j], fun i => by linarith [hj i]⟩

theorem frame_conj_dec {Q : Matrix (Fin m) (Fin r) ℝ} {Q' : Matrix (Fin n) (Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    (hQ' : Q'ᵀ * Q' = 1) (γ : Fin r → ℝ) : Qᵀ * dec Q γ Q' * Q' = Matrix.diagonal γ := by
  rw [Matrix.mul_assoc, dec_mul_frame hQ', ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- The two estimates that replace a Lipschitz bound of `Φ_p` in Lemma 9 of the written proof. -/
theorem sdir_local (hr : 0 < r) {p : ℝ≥0} (hp : 2 ≤ p) {Q : Matrix (Fin m) (Fin r) ℝ} {Q' : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (hQ' : Q'ᵀ * Q' = 1) {γ : Fin r → ℝ} (hγ : ∀ i, 0 < γ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > (0 : ℝ), ∀ G : Matrix (Fin m) (Fin n) ℝ, nF (G - dec Q γ Q') ≤ δ →
      G ≠ 0 ∧ nF (sdir p G - refl Q * sdir p G * refl Q') ≤ C * nF (G - refl Q * G * refl Q') ∧
      (refl Q * G * refl Q' = G → ∀ γ' : Fin r → ℝ, nF (dec Q γ' Q' - dec Q γ Q') ≤ δ →
        nF (sdir p G - sdir p (dec Q γ' Q')) ≤ C * nF (G - dec Q γ' Q') +
          C * nF ((1 - Q * Qᵀ) * G * (1 - Q' * Q'ᵀ)) ^ (1 / ((p : ℝ) - 1))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ≥0) < p := lt_of_lt_of_le one_lt_two hp
  have hpe : (1 : ℝ≥0∞) < p := coe_gt hp1
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hpe).ne'
  set e : ℝ := 1 / ((p : ℝ) - 1) with he
  have he0 : 0 < e := one_div_pos.2 (by linarith)
  have he1 : e ≤ 1 := by rw [he, div_le_one (by linarith)]; linarith
  obtain ⟨μ, hμ, hμγ⟩ := exists_quarter hr hγ
  obtain ⟨C₁, hC₁, h1⟩ := power_offdiag hQ hQ' he0 he1 hμ hμγ
  obtain ⟨C₂, hC₂, h2⟩ := power_block hQ hQ' he0 he1 hμ hμγ
  set G₀ := dec Q γ Q' with hG₀
  have hG₀0 : G₀ ≠ 0 := fun h0 => by
    have h3 := frame_conj_dec hQ hQ' γ
    rw [← hG₀, h0, Matrix.mul_zero, Matrix.zero_mul] at h3
    have h4 := congrFun (congrFun h3 ⟨0, hr⟩) ⟨0, hr⟩
    rw [Matrix.diagonal_apply_eq] at h4
    exact (hγ ⟨0, hr⟩).ne h4
  have hd0 := dnorm_pos hpe hG₀0
  obtain ⟨K, t, ht, hK⟩ := (Real.contDiffAt_rpow_const (n := 1) (p := e) (Or.inl hd0.ne')).exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 ht
  set c := √((m : ℝ) * n * n) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set D := (dnorm p G₀ / 2) ^ e with hD
  have hD0 : 0 < D := by positivity
  set δ := min (μ / (r + 1)) (min (ρ / 2) (dnorm p G₀ / 2) / (c + 1)) with hδ
  have hr0 : (0 : ℝ) < r + 1 := by positivity
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos (lt_min (by positivity) (by positivity)) (by positivity))
  have hδ1 : r * δ ≤ μ := by
    have h3 : δ ≤ μ / (r + 1) := min_le_left _ _
    rw [le_div_iff₀ hr0] at h3
    nlinarith
  have hδ2 : c * δ ≤ min (ρ / 2) (dnorm p G₀ / 2) := by
    have h3 : δ ≤ min (ρ / 2) (dnorm p G₀ / 2) / (c + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  have hcomp : ∀ A : Matrix (Fin m) (Fin n) ℝ, nF (Qᵀ * A * Q') ≤ r * nF A := fun A => by
    refine (nF_mul _ _).trans ?_
    rw [nF_orth hQ']
    have h3 := nF_mul Qᵀ A
    rw [nF_transpose, nF_orth hQ] at h3
    calc _ ≤ √r * nF A * √r := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ = √r * √r * nF A := by ring
      _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg r)]
  have hdiag : ∀ A : Matrix (Fin m) (Fin n) ℝ, nF (A - G₀) ≤ δ → nF (Qᵀ * A * Q' - Matrix.diagonal γ) ≤ μ := fun A hA => by
    rw [← frame_conj_dec hQ hQ' γ, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (hcomp _).trans ((mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg r)).trans hδ1)
  have hdn : ∀ A : Matrix (Fin m) (Fin n) ℝ, nF (A - G₀) ≤ δ → dnorm p A ∈ t ∧ dnorm p G₀ / 2 ≤ dnorm p A := fun A hA => by
    have h3 := (abs_dnorm_sub_le hpe A G₀).trans ((mul_le_mul_of_nonneg_left hA hc0).trans hδ2)
    refine ⟨hρt ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      exact (h3.trans (min_le_left _ _)).trans_lt (by linarith)
    · have h4 := (abs_le.1 (h3.trans (min_le_right _ _))).1
      linarith
  have hN : ∀ A : Matrix (Fin m) (Fin n) ℝ, nF (A - G₀) ≤ δ → 0 < dnorm p A ^ e ∧ (dnorm p A ^ e)⁻¹ ≤ D⁻¹ := fun A hA => by
    have h3 := (hdn A hA).2
    have h4 : D ≤ dnorm p A ^ e := Real.rpow_le_rpow (by positivity) h3 he0.le
    exact ⟨hD0.trans_le h4, inv_anti₀ hD0 h4⟩
  refine ⟨D⁻¹ * (C₁ + C₂ + K * c * c), by positivity, δ, hδ0, fun G hG => ⟨?_, ?_, ?_⟩⟩
  · rintro rfl
    have h3 := (hdn _ hG).2
    rw [dnorm_zero hpe] at h3
    linarith
  · have h3 := h1 G (hdiag G hG)
    obtain ⟨h4, h5⟩ := hN G hG
    rw [sdir_eq hp1, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, nF_smul, abs_of_pos (inv_pos.2 h4)]
    calc _ ≤ D⁻¹ * (C₁ * nF (G - refl Q * G * refl Q')) := mul_le_mul h5 h3 (nF_nonneg _) (by positivity)
      _ = D⁻¹ * C₁ * nF (G - refl Q * G * refl Q') := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (nF_nonneg _)
        have : (0 : ℝ) ≤ K * c * c := by positivity
        linarith
  · intro hRG γ' hγ'
    set Gh := dec Q γ' Q' with hGh
    have hγμ : ∀ i, μ ≤ γ' i := fun i => by
      have h3 := (hcomp (Gh - G₀)).trans ((mul_le_mul_of_nonneg_left hγ' (Nat.cast_nonneg r)).trans hδ1)
      rw [Matrix.mul_sub, Matrix.sub_mul, frame_conj_dec hQ hQ', frame_conj_dec hQ hQ', Matrix.diagonal_sub] at h3
      have h4 := (abs_entry_le_nF _ i i).trans h3
      rw [Matrix.diagonal_apply_eq] at h4
      have h5 := (abs_le.1 h4).1
      have := hμγ i
      linarith
    have h3 := h2 G (hdiag G hG) hRG γ' hγμ
    obtain ⟨h4, h5⟩ := hN G hG
    obtain ⟨h6, h7⟩ := hN Gh hγ'
    set N := dnorm p G ^ e
    set N' := dnorm p Gh ^ e
    set z := nF ((1 - Q * Qᵀ) * G * (1 - Q' * Q'ᵀ)) ^ e
    have hz : 0 ≤ z := Real.rpow_nonneg (nF_nonneg _) _
    have hNN : |N' - N| ≤ K * (c * nF (G - Gh)) := by
      have h8 := hK.dist_le_mul _ (hdn Gh hγ').1 _ (hdn G hG).1
      rw [Real.dist_eq, Real.dist_eq] at h8
      refine h8.trans (mul_le_mul_of_nonneg_left ?_ K.2)
      rw [nF_sub_comm]
      exact abs_dnorm_sub_le hpe _ _
    have hS : nF (sdir p Gh) ≤ c :=
      (nF_le_schatten hp0 _).trans (mul_le_of_le_one_right hc0 (sdir_spec hpe Gh).1)
    have key : sdir p G - sdir p Gh = N⁻¹ • (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) Gh) +
        (N⁻¹ * (N' - N)) • sdir p Gh := by
      rw [sdir_eq hp1 G, sdir_eq hp1 Gh, smul_smul, smul_sub, sub_add, ← sub_smul]
      congr 2
      change N'⁻¹ = N⁻¹ - N⁻¹ * (N' - N) * N'⁻¹
      field_simp
      ring
    have h8 : nF (G - Gh) ≥ 0 := nF_nonneg _
    have hN0 : 0 ≤ N⁻¹ := (inv_pos.2 h4).le
    rw [key]
    refine (nF_add _ _).trans ?_
    rw [nF_smul, nF_smul, abs_mul, abs_of_nonneg hN0]
    have e1 : N⁻¹ * nF (sfun (fun x => x ^ e) G - sfun (fun x => x ^ e) Gh) ≤
        D⁻¹ * (C₂ * nF (G - Gh) + C₂ * z) := mul_le_mul h5 h3 (nF_nonneg _) (by positivity)
    have e2 : N⁻¹ * |N' - N| * nF (sdir p Gh) ≤ D⁻¹ * (K * (c * nF (G - Gh))) * c :=
      mul_le_mul (mul_le_mul h5 hNN (abs_nonneg _) (by positivity)) hS (nF_nonneg _) (by positivity)
    have hDi : 0 < D⁻¹ := inv_pos.2 hD0
    have hKc : (0 : ℝ) ≤ K * c * c := by positivity
    calc _ ≤ D⁻¹ * (C₂ * nF (G - Gh) + C₂ * z) + D⁻¹ * (K * (c * nF (G - Gh))) * c := add_le_add e1 e2
      _ = D⁻¹ * (C₂ + K * c * c) * nF (G - Gh) + D⁻¹ * C₂ * z := by ring
      _ ≤ D⁻¹ * (C₁ + C₂ + K * c * c) * nF (G - Gh) + D⁻¹ * (C₁ + C₂ + K * c * c) * z := by
        refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hDi.le) h8)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hDi.le) hz)

end

end SchattenPDeepLinearCriticalExponents
