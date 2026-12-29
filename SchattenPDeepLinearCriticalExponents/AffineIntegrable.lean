/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import SchattenPDeepLinearCriticalExponents.Defs

/-!
# Negative powers of functions that are affine in each variable

Let `F` be a continuous function of finitely many real variables that is affine in each variable
separately and not identically zero, and let `0 < β < 1`. Then `|F| ^ (-β)` has a finite integral
over every bounded cube. The same is stated for functions of the weights and closed balls. This
replaces the dimension theory of Section 4 of the written proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

section

/-- A function of finitely many real variables that is affine in each of them separately. -/
def IsMultiAffine {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ (i : ι) (x : ι → ℝ), ∃ a b : ℝ, ∀ t : ℝ, F (Function.update x i t) = a + t * b

/-- The power `|x| ^ (-β)`, with the value `∞` at `0`. -/
def npow (β x : ℝ) : ℝ≥0∞ := ENNReal.ofReal |x| ^ (-β)

theorem continuous_npow (β : ℝ) : Continuous (npow β) :=
  ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp continuous_abs)

theorem npow_zero {β : ℝ} (hβ : 0 < β) : npow β 0 = ∞ := by
  rw [npow, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]

theorem npow_ne_top (β : ℝ) {x : ℝ} (hx : x ≠ 0) : npow β x ≠ ∞ :=
  ENNReal.rpow_ne_top_of_ne_zero (by simpa using hx) ENNReal.ofReal_ne_top

theorem npow_mul (β x y : ℝ) (hx : x ≠ 0) : npow β (x * y) = npow β x * npow β y := by
  rw [npow, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _

theorem npow_eq (β : ℝ) {x : ℝ} (hx : x ≠ 0) : npow β x = ENNReal.ofReal (|x| ^ (-β)) :=
  ENNReal.ofReal_rpow_of_pos (abs_pos.2 hx)

theorem lintegral_npow_shift {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (R : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ c : ℝ, ∫⁻ t in Icc (-R) R, npow β (t + c) ≤ K := by
  have h1 : ∫⁻ t in Icc (-1 : ℝ) 1, npow β t ≠ ∞ := by
    have h2 : IntervalIntegrable (fun x : ℝ => |x| ^ (-β)) volume (-1) 1 := by
      have h3 : ∀ {c : ℝ}, 0 ≤ c → IntervalIntegrable (fun x : ℝ => |x| ^ (-β)) volume 0 c := fun {c} hc => by
        refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) (r := -β) (by linarith)).congr ?_
        intro x hx
        rw [uIoc_of_le hc] at hx
        simp only [abs_of_pos hx.1]
      have h4 := (IntervalIntegrable.iff_comp_neg (by simp)).1 (h3 (c := 1) zero_le_one)
      simp only [abs_neg, neg_zero] at h4
      exact h4.symm.trans (h3 zero_le_one)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at h2
    have h5 := h2.2
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)] at h5
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h5)
    refine setLIntegral_congr_fun_ae measurableSet_Icc ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with x hx _
    exact npow_eq β hx
  refine ⟨(∫⁻ t in Icc (-1 : ℝ) 1, npow β t) + volume (Icc (-R) R), ENNReal.add_ne_top.2 ⟨h1, by simp⟩, fun c => ?_⟩
  have hm : Measurable (npow β) := (continuous_npow β).measurable
  calc ∫⁻ t in Icc (-R) R, npow β (t + c)
      ≤ ∫⁻ t in Icc (-R) R, ((Icc (-1 : ℝ) 1).indicator (npow β) (t + c) + 1) := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t + c ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem ht]; exact le_self_add
        · rw [indicator_of_notMem ht, zero_add]
          have h2 : 1 ≤ |t + c| := by
            by_contra h3; push Not at h3
            exact ht ⟨(abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩
          rw [npow, ENNReal.rpow_neg]
          exact ENNReal.inv_le_one.2 (ENNReal.one_le_rpow (by simpa using ENNReal.ofReal_le_ofReal h2) hβ)
    _ = (∫⁻ t in Icc (-R) R, (Icc (-1 : ℝ) 1).indicator (npow β) (t + c)) + volume (Icc (-R) R) := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ (∫⁻ t, (Icc (-1 : ℝ) 1).indicator (npow β) (t + c)) + volume (Icc (-R) R) := by
        gcongr; exact Measure.restrict_le_self
    _ = _ := by
        rw [lintegral_add_right_eq_self (fun t => (Icc (-1 : ℝ) 1).indicator (npow β) t) c, lintegral_indicator measurableSet_Icc]

/-- This replaces the dimension theory of Section 4 of the written proof; the induction is over the
number of variables. -/
theorem lintegral_npow_fin {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (R : ℝ) (hR : 0 ≤ R) : ∀ (n : ℕ) (F : (Fin n → ℝ) → ℝ), Continuous F →
    IsMultiAffine F → (∃ x, F x ≠ 0) → ∫⁻ x in Icc (fun _ => -R) (fun _ => R), npow β (F x) ≠ ∞ := by
  intro n
  induction n with
  | zero =>
    rintro F - - ⟨x₀, hx⟩
    have h1 : ∀ x, npow β (F x) = npow β (F x₀) := fun x => by rw [Subsingleton.elim x x₀]
    simp only [h1, lintegral_const]
    refine ENNReal.mul_ne_top (npow_ne_top β hx) ?_
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc.measure_lt_top).ne
  | succ n ih =>
    intro F hF hA hne
    obtain ⟨K, hK, hK1⟩ := lintegral_npow_shift hβ hβ1 R
    set A : (Fin n → ℝ) → ℝ := fun y => F (Fin.cons 0 y) with hAdef
    set B : (Fin n → ℝ) → ℝ := fun y => F (Fin.cons 1 y) - F (Fin.cons 0 y) with hBdef
    have hcons : ∀ t : ℝ, Continuous fun y : Fin n → ℝ => (Fin.cons t y : Fin (n + 1) → ℝ) := fun t =>
      continuous_pi fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using continuous_const
        · simpa using continuous_apply j
    have hAc : Continuous A := hF.comp (hcons 0)
    have hBc : Continuous B := (hF.comp (hcons 1)).sub hAc
    have hexp : ∀ t y, F (Fin.cons t y) = A y + t * B y := by
      intro t y
      obtain ⟨a, b, h1⟩ := hA 0 (Fin.cons 0 y)
      simp only [Fin.update_cons_zero] at h1
      simp only [hAdef, hBdef, h1]; ring
    have hmaff : ∀ t : ℝ, IsMultiAffine fun y : Fin n → ℝ => F (Fin.cons t y) := by
      intro t i y
      obtain ⟨a, b, h1⟩ := hA i.succ (Fin.cons t y)
      refine ⟨a, b, fun u => ?_⟩
      rw [← h1]
      change F (Fin.cons t (Function.update y i u)) = _
      rw [Fin.cons_update]
    have hAa : IsMultiAffine A := hmaff 0
    have hBa : IsMultiAffine B := by
      intro i y
      obtain ⟨a, b, h1⟩ := hmaff 1 i y
      obtain ⟨a', b', h2⟩ := hmaff 0 i y
      exact ⟨a - a', b - b', fun t => by simp only [hBdef, h1, h2]; ring⟩
    have hvp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hset : (Icc (fun _ => -R) (fun _ => R) : Set (Fin (n + 1) → ℝ)) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹' (Icc (-R) R ×ˢ Icc (fun _ => -R) (fun _ => R)) := by
      ext x
      simp only [mem_Icc, Pi.le_def, mem_preimage, mem_prod, Fin.forall_fin_succ]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      tauto
    have hint : ∫⁻ x in Icc (fun _ => -R) (fun _ => R), npow β (F x) =
        ∫⁻ y in Icc (fun _ => -R) (fun _ => R), ∫⁻ t in Icc (-R) R, npow β (A y + t * B y) := by
      have h1 : ∀ x : Fin (n + 1) → ℝ, npow β (F x) =
          (fun q : ℝ × (Fin n → ℝ) => npow β (A q.2 + q.1 * B q.2)) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 x) := by
        intro x
        have h2 : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        conv_lhs => rw [h2, hexp]
        rfl
      simp only [h1]
      rw [hset, hvp.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
        (fun q : ℝ × (Fin n → ℝ) => npow β (A q.2 + q.1 * B q.2))]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [lintegral_prod_symm]
      exact ((continuous_npow β).comp ((hAc.comp continuous_snd).add (continuous_fst.mul (hBc.comp continuous_snd)))).measurable.aemeasurable
    rw [hint]
    by_cases hB0 : ∃ y, B y ≠ 0
    · have h2 := ih B hBc hBa hB0
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩) h2) ?_
      rw [← lintegral_const_mul (K + 1) (f := fun y => npow β (B y)) ((continuous_npow β).comp hBc).measurable]
      refine lintegral_mono fun y => ?_
      by_cases hy : B y = 0
      · rw [hy, npow_zero hβ, ENNReal.mul_top (by simp)]; exact le_top
      · have h3 : ∀ t, npow β (A y + t * B y) = npow β (B y) * npow β (t + A y / B y) := fun t => by
          rw [← npow_mul _ _ _ hy]; congr 1; field_simp; ring
        simp only [h3]
        rw [lintegral_const_mul _ (f := fun t => npow β (t + A y / B y)) ((continuous_npow β).comp (continuous_id.add continuous_const)).measurable, mul_comm]
        gcongr
        exact (hK1 _).trans le_self_add
    · push Not at hB0
      have hA0 : ∃ y, A y ≠ 0 := by
        obtain ⟨x, hx⟩ := hne
        refine ⟨Fin.tail x, fun h => hx ?_⟩
        rw [← Fin.cons_self_tail x, hexp, h, hB0]; simp
      have h2 := ih A hAc hAa hA0
      simp only [hB0, mul_zero, add_zero, lintegral_const, Measure.restrict_apply_univ]
      rw [lintegral_mul_const _ (f := fun y => npow β (A y)) ((continuous_npow β).comp hAc).measurable]
      exact ENNReal.mul_ne_top h2 (by simp)

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- A function of the weights that is affine in every single entry of every layer. -/
def IsEntryAffine (F : Layers h → ℝ) : Prop :=
  ∀ (l : Fin L) (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) (W : Layers h), ∃ a b : ℝ, ∀ t : ℝ,
    F (Function.update W l (Function.update (W l) i (Function.update (W l i) j t))) = a + t * b

theorem haar_pi {n : ℕ} {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasureSpace (E i)]
    [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)] (H : ∀ i, (volume : Measure (E i)).IsAddHaarMeasure) :
    (volume : Measure ((i : Fin n) → E i)).IsAddHaarMeasure := by
  have h1 : ∀ i, SecondCountableTopology (E i) := fun i => by
    have := FiniteDimensional.proper_real (E i)
    infer_instance
  rw [volume_pi]
  infer_instance

/-- Needed for the invariance of volume under translations of the weights. -/
theorem haar_layers (h : Fin (L + 1) → ℕ) : (volume : Measure (Layers h)).IsAddHaarMeasure :=
  haar_pi fun _ => haar_pi fun _ => haar_pi fun _ => inferInstance

/-- The same for functions of the weights of a network. -/
theorem lintegral_npow_layers {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {F : Layers h → ℝ} (hF : Continuous F) (hA : IsEntryAffine F)
    (hne : ∃ W, F W ≠ 0) (R : ℝ) : ∫⁻ W in Metric.closedBall (0 : Layers h) R, npow β (F W) ≠ ∞ := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [Metric.closedBall_eq_empty.2 hR]; simp
  set σ := Σ l : Fin L, Fin (h l.succ) × Fin (h l.castSucc) with hσ
  set e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ with he
  set E : (Fin (Fintype.card σ) → ℝ) ≃ₗ[ℝ] Layers h :=
    { toFun := fun x l i j => x (e ⟨l, (i, j)⟩)
      invFun := fun W k => W (e.symm k).1 (e.symm k).2.1 (e.symm k).2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by funext k; simp
      right_inv := fun W => by
        funext l i j
        change (fun p : σ => W p.1 p.2.1 p.2.2) (e.symm (e ⟨l, (i, j)⟩)) = _
        rw [e.symm_apply_apply] } with hE
  set E' := E.toContinuousLinearEquiv with hE'
  have hupd : ∀ x k t, E (Function.update x k t) = Function.update (E x) (e.symm k).1 (Function.update (E x (e.symm k).1) (e.symm k).2.1
      (Function.update (E x (e.symm k).1 (e.symm k).2.1) (e.symm k).2.2 t)) := by
    intro x k t
    obtain ⟨⟨l, i, j⟩, rfl⟩ := e.surjective k
    rw [Equiv.symm_apply_apply]
    funext l' i' j'
    change Function.update x (e ⟨l, i, j⟩) t (e ⟨l', (i', j')⟩) = _
    by_cases hl : l' = l
    · subst hl
      rw [Function.update_self]
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self]
        by_cases hj : j' = j
        · subst hj
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (e.injective h)).2)).2)]; rfl
      · rw [Function.update_of_ne hi, Function.update_of_ne (fun h => hi (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (e.injective h)).2)).1)]; rfl
    · rw [Function.update_of_ne hl, Function.update_of_ne (fun h => hl (by have := e.injective h; exact congrArg Sigma.fst this))]; rfl
  have h1 := lintegral_npow_fin hβ hβ1 R hR _ (F ∘ E) (hF.comp E'.continuous) (fun k x => by
    obtain ⟨a, b, h2⟩ := hA (e.symm k).1 (e.symm k).2.1 (e.symm k).2.2 (E x)
    exact ⟨a, b, fun t => by rw [Function.comp_apply, hupd, h2]⟩) (by
    obtain ⟨W, hW⟩ := hne
    exact ⟨E.symm W, by rw [Function.comp_apply, E.apply_symm_apply]; exact hW⟩)
  have hhaar : (Measure.map E' (volume : Measure (Fin (Fintype.card σ) → ℝ))).IsAddHaarMeasure := E'.isAddHaarMeasure_map _
  have := haar_layers h
  have h3 := Measure.isAddLeftInvariant_eq_smul (volume : Measure (Layers h)) (Measure.map E' volume)
  rw [h3, Measure.restrict_smul, lintegral_smul_measure]
  refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
  have hmeas : Measurable fun W => npow β (F W) := ((continuous_npow β).comp hF).measurable
  rw [Measure.restrict_map E'.continuous.measurable Metric.isClosed_closedBall.measurableSet,
    lintegral_map hmeas E'.continuous.measurable]
  refine ne_top_of_le_ne_top h1 (lintegral_mono_set ?_)
  intro x hx
  have h4 : ‖E x‖ ≤ R := mem_closedBall_zero_iff.1 hx
  have h5 : ∀ k, |x k| ≤ R := by
    intro k
    have h6 : x k = E x (e.symm k).1 (e.symm k).2.1 (e.symm k).2.2 := by
      change x k = x (e (e.symm k)); rw [e.apply_symm_apply]
    rw [h6, ← Real.norm_eq_abs]
    exact ((norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (norm_le_pi_norm (E x) _))).trans h4
  exact ⟨fun k => (abs_le.1 (h5 k)).1, fun k => (abs_le.1 (h5 k)).2⟩

end

end SchattenPDeepLinearCriticalExponents
