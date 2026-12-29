/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.LowCritical
public import SchattenPDeepLinearCriticalExponents.TrappedPair
public import SchattenPDeepLinearCriticalExponents.AffineIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Starts that stay near the lower states

Section 5 of the written proof, for `L = 2`, `p > 2`, a target of rank `r ≥ 1` and widths at least
`r`: for every `g` below the largest alignment there is `e > 0` such that, for every `n ≥ 1`, the
starts of the early flow from which some solution, divided by `n + t`, stays within `e` of the
members of `K` with alignment at most `g` form a null set.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

/-- The members of `K` with alignment at most `g`. -/
def lowPart (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (g : ℝ) : Set (Layers h) :=
  {W | W ∈ criticalSet p M ∧ align p M W ≤ g}

theorem isCompact_lowPart (hL : 0 < L) {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (g : ℝ) :
    IsCompact (lowPart p M g) := by
  have h1 : lowPart p M g = criticalSet p M ∩ {W : Layers h | frob M (net W) ≤ g} := by
    ext W
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (criticalSet_align hL (coe_gt hp) h1).symm.le.trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (criticalSet_align hL (coe_gt hp) h1).le.trans h2⟩
  rw [h1]
  exact (isCompact_criticalSet hL (coe_gt hp) M).inter_right (isClosed_le (continuous_f M) continuous_const)

/-- The starts of the early flow from which some solution, divided by `n + t`, stays within `e` of the members of `K` with
alignment at most `g`. -/
def shadow (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (g e : ℝ) (n : ℕ) : Set (Layers h) :=
  {x | ∃ Y : ℝ → Layers h, GFlow p M 0 Y ∧ Y 0 = x ∧ ∀ t : ℝ, 0 ≤ t → ((n : ℝ) + t)⁻¹ • Y t ∈ Metric.cthickening e (lowPart p M g)}

theorem isClosed_shadow {p : ℝ≥0} (hp : 1 < p) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (g e : ℝ) (n : ℕ) :
    IsClosed (shadow p M g e n) := by
  refine IsSeqClosed.isClosed fun x w hx hw => ?_
  choose Y hY hY0 hYt using hx
  obtain ⟨φ, Z, hφ, hZ, hZ0, hu⟩ := exists_limit_gflow (coe_gt hp) M (c := fun _ => 0) (c₀ := 0) tendsto_const_nhds
    (z := Y) hY (w := w) (by simpa only [hY0] using hw)
  refine ⟨Z, hZ, hZ0, fun t ht => ?_⟩
  have h1 := (hu t).tendsto_at (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  exact Metric.isClosed_cthickening.mem_of_tendsto (h1.const_smul _) (Eventually.of_forall fun k => hYt (φ k) t ht)

variable {h : Fin (2 + 1) → ℕ}

/-- **Section 5 for two layers.** In the proof, translates of a piece of the set along one direction `ζ`
are disjoint. -/
theorem shadow_null (hr : 0 < r) {p : ℝ≥0} (hp : 2 < p) {M : Matrix (Fin (h (Fin.last 2))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last 2))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k) {g : ℝ} (hg : g < jmax 2 p M) :
    ∃ e > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → volume (shadow (h := h) p M g e n) = 0 := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  obtain ⟨s₀, hs₀, hs⟩ : ∃ s₀ > (0 : ℝ), ∀ i, s₀ ≤ s i :=
    ⟨s ⟨r - 1, by omega⟩, hM.2.2.2.1 _, fun i => hM.2.2.1 (by rw [Fin.le_def]; simp only; omega)⟩
  obtain ⟨s₁, hs₁0, hs₁⟩ : ∃ s₁ > (0 : ℝ), ∀ i, |s i| ≤ s₁ :=
    ⟨s ⟨0, hr⟩, hM.2.2.2.1 _, fun i => by
      rw [abs_of_pos (hM.2.2.2.1 i)]; exact hM.2.2.1 (by rw [Fin.le_def]; exact Nat.zero_le _)⟩
  obtain ⟨μ, hμ, R, hR, hlow⟩ := critical_low hp hM hs₀ hs
  have hc0 : 0 ≤ √r * layF h := mul_nonneg (Real.sqrt_nonneg _) (layF_nonneg h)
  obtain ⟨ε₀, hε₀, hno⟩ := no_trapped_pair (m := h 1) hp hs₀ hs hs₁0 hs₁ hμ hR
    (K₀ := √r * layF h * layBound h) (mul_nonneg hc0 (layBound_nonneg h))
  obtain ⟨e, he, heε⟩ : ∃ e > (0 : ℝ), √r * layF h * e ≤ ε₀ := by
    refine ⟨ε₀ / (√r * layF h + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hK := isCompact_lowPart (h := h) two_pos hp1 M g
  have hthick : ∀ x : Layers h, x ∈ Metric.cthickening e (lowPart p M g) → ∃ W ∈ lowPart p M g, dist x W ≤ e := fun x hx => by
    rw [hK.cthickening_eq_biUnion_closedBall he.le] at hx
    simpa using hx
  have hlow' : ∀ W ∈ lowPart (h := h) p M g, LowState s μ R (redA U W) ∧ redA U W = redB V W := fun W hW =>
    hlow W hW.1 (hW.2.trans_lt hg)
  have hnA : ∀ x W : Layers h, ∀ e', dist x W ≤ e' → nF (redA U x - redA U W) ≤ √r * layF h * e' := fun x W e' hx => by
    rw [← redA_sub]
    exact (redA_le hM.1 _).trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hc0)
  have hnB : ∀ x W : Layers h, ∀ e', dist x W ≤ e' → nF (redB V x - redB V W) ≤ √r * layF h * e' := fun x W e' hx => by
    rw [← redB_sub]
    exact (redB_le hM.2.1 _).trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hc0)
  refine ⟨e, he, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have htr : ∀ Y : ℝ → Layers h, (∀ t : ℝ, 0 ≤ t → ((n : ℝ) + t)⁻¹ • Y t ∈ Metric.cthickening e (lowPart p M g)) →
      Trapped s μ R ε₀ n (fun t => redA U (Y t)) fun t => redB V (Y t) := fun Y hY t ht => by
    obtain ⟨W, hW, hd⟩ := hthick _ (hY t ht)
    obtain ⟨h1, h2⟩ := hlow' W hW
    refine ⟨redA U W, h1, ?_, ?_⟩
    · rw [← redA_smul]; exact (hnA _ _ _ hd).trans heε
    · rw [← redB_smul, h2]; exact (hnB _ _ _ hd).trans heε
  -- a finite cover
  obtain ⟨F, hFK, hFcov⟩ := hK.elim_finite_subcover_image (b := lowPart p M g) (c := fun W => Metric.ball W e)
    (fun W _ => Metric.isOpen_ball) (fun W hW => mem_biUnion hW (Metric.mem_ball_self he))
  have hcov : shadow p M g e n ⊆ ⋃ W ∈ F, shadow p M g e n ∩ {x | dist ((n : ℝ)⁻¹ • x) W ≤ 2 * e} := by
    intro x hx
    obtain ⟨Y, -, hY0, hYt⟩ := id hx
    obtain ⟨W, hW, hd⟩ := hthick _ (hYt 0 le_rfl)
    obtain ⟨W', hW', hd'⟩ := mem_iUnion₂.1 (hFcov.2 hW)
    refine mem_iUnion₂.2 ⟨W', hW', hx, ?_⟩
    rw [add_zero, hY0] at hd
    exact (dist_triangle _ W _).trans (by linarith [Metric.mem_ball.1 hd'])
  refine measure_mono_null hcov ((measure_biUnion_null_iff hFcov.1.countable).2 fun W hW => ?_)
  have hWK : W ∈ lowPart p M g := hFK hW
  obtain ⟨hWl, hWe⟩ := hlow' W hWK
  obtain ⟨z, hz, hPz⟩ := hWl.exists_direction hμ (hw 1)
  obtain ⟨ζ, hζA, hζB⟩ := exists_lift hM z
  have hmeas : MeasurableSet (shadow p M g e n ∩ {x : Layers h | dist ((n : ℝ)⁻¹ • x) W ≤ 2 * e}) :=
    ((isClosed_shadow hp1 M g e n).inter (isClosed_le ((continuous_const_smul _).dist continuous_const)
      continuous_const)).measurableSet
  have := haar_layers h
  refine Measure.addHaar_eq_zero_of_disjoint_translates (volume : Measure (Layers h)) (fun k : ℕ => (1 / ((k : ℝ) + 1)) • ζ)
    ?_ ?_ hmeas
  · refine isBounded_iff_forall_norm_le.2 ⟨‖ζ‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    nlinarith [norm_nonneg ζ]
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨_, rfl, x₁, ⟨⟨Y, hY, hY0, hYt⟩, hx₁⟩, h1⟩ ⟨_, rfl, x₂, ⟨⟨Y', hY', hY'0, hY't⟩, hx₂⟩, h2⟩
  simp only at h1 h2
  set a : ℝ := 1 / ((j : ℝ) + 1) - 1 / ((i : ℝ) + 1) with ha
  have ha0 : a ≠ 0 := by
    intro h0
    apply hij
    have h3 : (1 : ℝ) / ((j : ℝ) + 1) = 1 / ((i : ℝ) + 1) := by linarith
    have h4 : (j : ℝ) + 1 = i + 1 := by
      have := congrArg (fun x : ℝ => x⁻¹) h3
      simpa using this
    have h5 : (j : ℝ) = i := by linarith
    exact (Nat.cast_injective h5).symm
  have h3 : x₁ - x₂ = a • ζ := by
    have h4 : (1 / ((i : ℝ) + 1)) • ζ + x₁ = (1 / ((j : ℝ) + 1)) • ζ + x₂ := h1.trans h2.symm
    rw [ha, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm x₁, h4]
  have hst : ∀ x : Layers h, dist ((n : ℝ)⁻¹ • x) W ≤ 2 * e →
      nF ((n : ℝ)⁻¹ • redA U x - redA U W) ≤ 2 * ε₀ ∧ nF ((n : ℝ)⁻¹ • redB V x - redA U W) ≤ 2 * ε₀ := fun x hx => by
    refine ⟨?_, ?_⟩
    · rw [← redA_smul]; exact (hnA _ _ _ hx).trans (by linarith)
    · rw [← redB_smul, hWe]; exact (hnB _ _ _ hx).trans (by linarith)
  refine hno n hn1 _ _ _ _ (hY.reduced hp1 hM) (hY'.reduced hp1 hM) (htr Y hYt) (htr Y' hY't) (redA U W) (a • z) ?_ ?_ ?_ ?_
    (smul_ne_zero ha0 hz) (by rw [Pp_smul, hPz]) ?_ ?_
  · simp only [hY0]; exact (hst x₁ hx₁).1
  · simp only [hY0]; exact (hst x₁ hx₁).2
  · simp only [hY'0]; exact (hst x₂ hx₂).1
  · simp only [hY'0]; exact (hst x₂ hx₂).2
  · simp only [hY0, hY'0]; rw [← redA_sub, h3, redA_smul, hζA]
  · simp only [hY0, hY'0]; rw [← redB_sub, h3, redB_smul, hζB]

end SchattenPDeepLinearCriticalExponents
