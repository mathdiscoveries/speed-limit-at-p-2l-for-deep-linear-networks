/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.Products
public import SchattenPDeepLinearCriticalExponents.Rescale

/-!
# The speed limit and the setting

For `L ≥ 2`: the universal time limit for paths of speed at most one and the existence of solutions, for `1
< p ≤ ∞`; the uniqueness of the steepest direction for a nonzero gradient, and the early flow as a
limit of the rescaled flow, for `1 < p < ∞`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

theorem toReal_nn (p : ℝ≥0) : ((p : ℝ≥0∞)).toReal = p := ENNReal.coe_toReal p

theorem coe_gt {p : ℝ≥0} (hp : 1 < p) : (1 : ℝ≥0∞) < p := by exact_mod_cast hp

theorem sdir_dec {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ≥0} (hp : 1 < p)
    {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    sdir p (dec U a V) = ((∑ i, a i ^ ((p : ℝ) / (p - 1))) ^ (1 / (p : ℝ)))⁻¹ •
      dec U (fun i => a i ^ (1 / ((p : ℝ) - 1))) V := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < p - 1 := by linarith
  have h3 : (p : ℝ) / (p - 1) ≠ 0 := by positivity
  rw [sdir, ite_eq_right ENNReal.coe_ne_top, toReal_nn, sum_sval_dec hU hV ha
    (fun x => x ^ ((p : ℝ) / (p - 1))) (Real.zero_rpow h3),
    sfun_dec hU hV ha (f := fun x => x ^ (1 / ((p : ℝ) - 1))) (Real.zero_rpow (by positivity))]

/-- **The steepest direction.** Let `1 < p < ∞` and `G = A diag(g) Bᵀ ≠ 0`, where `A` and `B` have
orthonormal columns and all `g_i` are positive. Then `X = A diag(g ^ (1/(p-1))) Bᵀ / ‖g ^ (1/(p-1))‖_p`
is the only maximiser of `⟨G, X⟩` over the unit ball `‖X‖_p ≤ 1`. Here `‖g ^ (1/(p-1))‖_p = (∑ g_i ^
(p/(p-1))) ^ (1/p)`. -/
theorem steepest_direction_unique {m n k : ℕ} (hk : 0 < k) (p : ℝ≥0) (hp : 1 < p)
    (A : Matrix (Fin m) (Fin k) ℝ) (g : Fin k → ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hg : ∀ i, 0 < g i) (X : Matrix (Fin m) (Fin n) ℝ) :
    (schatten p X ≤ 1 ∧ ∀ Y : Matrix (Fin m) (Fin n) ℝ, schatten p Y ≤ 1 →
        frob (A * Matrix.diagonal g * Bᵀ) Y ≤ frob (A * Matrix.diagonal g * Bᵀ) X) ↔
      X = ((∑ i, g i ^ ((p : ℝ) / (p - 1))) ^ (1 / (p : ℝ)))⁻¹ •
        (A * Matrix.diagonal (fun i => g i ^ (1 / ((p : ℝ) - 1))) * Bᵀ) := by
  have hp1 : (1 : ℝ≥0∞) < p := coe_gt hp
  have hG : dec A g B ≠ 0 := by
    intro h
    have h1 := frob_dec_same hA hB g g
    rw [h, frob_zero_left] at h1
    have h2 := Finset.sum_pos (fun i (_ : i ∈ Finset.univ) => mul_pos (hg i) (hg i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    linarith
  have hs := sdir_dec hp hA hB fun i => (hg i).le
  have hspec := sdir_spec hp1 (dec A g B)
  change _ ↔ X = _ • dec A _ B
  rw [← hs]
  constructor
  · rintro ⟨h1, h2⟩
    exact eq_sdir hp1 ENNReal.coe_ne_top hG h1 (hspec.2 ▸ h2 _ hspec.1)
  · rintro rfl
    exact ⟨hspec.1, fun Y hY => (frob_le_dnorm hp1 _ hY).trans hspec.2.ge⟩

/-- **Solutions exist.** For `L ≥ 2` and `1 < p ≤ ∞`, the flow and the early flow have a solution on `[0,
∞)` from every start. So the statements about every solution from a start are never empty. -/
theorem solutions_exist {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0∞) (hp : 1 < p) (W₀ : Layers h) :
    (∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = W₀) ∧ ∃ W : ℝ → Layers h, EarlyFlow p M W ∧ W 0 = W₀ := by
  obtain ⟨W, h1, h2⟩ := exists_gflow hp M 1 W₀
  obtain ⟨W', h3, h4⟩ := exists_gflow hp M 0 W₀
  exact ⟨⟨W, flow_iff_gflow.2 h1, h2⟩, ⟨W', earlyFlow_iff_gflow.2 h3, h4⟩⟩

/-- Needed because curves of weights are functions on the whole real line. -/
theorem GFlow.congr {L : ℕ} {h : Fin (L + 1) → ℕ} {p : ℝ≥0∞} (hp : 1 < p) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    {W W' : ℝ → Layers h} (hW : GFlow p M c W) (h : ∀ t, 0 ≤ t → W' t = W t) : GFlow p M c W' := by
  obtain ⟨h1, h2⟩ := hW.energy hp
  refine Energy.gflow hp ⟨fun a b ha hab l => ?_, fun t ht => ?_⟩
  · rw [h a ha, h b (ha.trans hab)]; exact h1 a b ha hab l
  · rw [h t ht, h 0 le_rfl, ← intervalIntegral.integral_congr (f := fun a => rate p M c (W a)) fun a ha => ?_]
    · exact h2 t ht
    · rw [uIcc_of_le ht] at ha
      simp only [h a ha.1]

/-- **The early flow is the limit of the flow near zero.** Let `L ≥ 2` and `1 < p < ∞`, let `ε_n → 0`
with `ε_n > 0`, and let `W_n` be solutions of the flow from `ε_n W̄`. A subsequence of the rescaled
curves `u ↦ W_n(ε_n u) / ε_n` converges, uniformly on every interval `[0, T]`, to a solution of the early
flow from `W̄`. Every such subsequential limit solves the early flow from `W̄`. If that solution is
unique on nonnegative times, the full sequence converges to it on every such interval. -/
theorem early_flow_is_limit {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0) (hp : 1 < p) (Wbar : Layers h) :
    ∀ (ε : ℕ → ℝ) (W : ℕ → ℝ → Layers h), (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      (∀ n, Flow p M (W n) ∧ W n 0 = ε n • Wbar) →
        (∃ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ ∧ EarlyFlow p M Y ∧ Y 0 = Wbar ∧
          ∀ T : ℝ, TendstoUniformlyOn (fun n u => (ε (φ n))⁻¹ • W (φ n) (ε (φ n) * u)) Y atTop
            (Icc 0 T)) ∧
        (∀ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ →
          (∀ T : ℝ, TendstoUniformlyOn (fun n u => (ε (φ n))⁻¹ • W (φ n) (ε (φ n) * u)) Y atTop
            (Icc 0 T)) → EarlyFlow p M Y ∧ Y 0 = Wbar) ∧
        (∀ Y : ℝ → Layers h, EarlyFlow p M Y → Y 0 = Wbar →
          (∀ Z : ℝ → Layers h, EarlyFlow p M Z → Z 0 = Wbar → ∀ t : ℝ, 0 ≤ t → Z t = Y t) →
          ∀ T : ℝ, TendstoUniformlyOn (fun n u => (ε n)⁻¹ • W n (ε n * u)) Y atTop (Icc 0 T)) := by
  intro ε W hε hε0 hW
  have hp1 : (1 : ℝ≥0∞) < p := coe_gt hp
  have hL0 : 0 < L := by omega
  have h1 : ∀ n, GFlow p M (1 * ε n ^ L) fun u => (ε n)⁻¹ • W n (ε n * u) := fun n =>
    (flow_iff_gflow.1 (hW n).1).rescale hL0 hp1 (hε n)
  have h2 : Tendsto (fun n => 1 * ε n ^ L) atTop (𝓝 0) := by
    simpa [hL0.ne'] using (hε0.pow L)
  have h3 : ∀ n, (ε n)⁻¹ • W n (ε n * 0) = Wbar := fun n => by
    rw [mul_zero, (hW n).2, smul_smul, inv_mul_cancel₀ (hε n).ne', one_smul]
  have sub (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :=
    exists_limit_gflow hp1 M (h2.comp hψ.tendsto_atTop)
      (z := fun n u => (ε (ψ n))⁻¹ • W (ψ n) (ε (ψ n) * u)) (fun n => h1 (ψ n)) (w := Wbar)
      (by simp only [h3]; exact tendsto_const_nhds)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨φ, Y, h4, h5, h6, h7⟩ := sub id strictMono_id
    exact ⟨φ, Y, h4, earlyFlow_iff_gflow.2 h5, h6, h7⟩
  · intro ψ Y hψ hu
    obtain ⟨φ, Z, hφ, hZ, hz0, hz⟩ := sub ψ hψ
    have heq : ∀ t : ℝ, 0 ≤ t → Y t = Z t := fun t ht =>
      tendsto_nhds_unique (((hu t).tendsto_at (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)).comp
        hφ.tendsto_atTop) ((hz t).tendsto_at ⟨ht, le_rfl⟩)
    exact ⟨earlyFlow_iff_gflow.2 (hZ.congr hp1 heq), (heq 0 le_rfl).trans hz0⟩
  · intro Y _ _ huniq T u hu
    by_contra hn
    obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
    obtain ⟨φ, Z, _, hZ, hz0, hz⟩ := sub ψ hψ
    obtain ⟨n, hn⟩ := ((hz T) u hu).exists
    apply hbad (φ n)
    intro x hx
    rw [← huniq Z (earlyFlow_iff_gflow.2 hZ) hz0 x hx.1]
    exact hn x hx

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem Speed.schatten_le {p : ℝ≥0∞} (hp : 1 < p) {W : ℝ → Layers h} (hW : Speed p W) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (l : Fin L) : schatten p (lay (W t) l) ≤ t - s + schatten p (lay (W s) l) := by
  have h1 := schatten_add_le hp (lay (W t) l - lay (W s) l) (lay (W s) l)
  rw [sub_add_cancel] at h1
  linarith [hW s t hs hst l]

/-- The exponent `p/L` at `p = 2 L`. -/
theorem two_L_div {p : ℝ≥0} (hL : 0 < L) (hp : p = 2 * L) : (p : ℝ≥0∞) / (L : ℝ≥0∞) = 2 := by
  rw [hp]
  push_cast
  exact ENNReal.mul_div_cancel_right (by simp [hL.ne']) (ENNReal.natCast_ne_top L)

/-- **Background, the speed limit.** Let `L ≥ 2` and `1 < p ≤ ∞`, and let the layers of a path start with
norm at most `ε` and move with speed at most one in the Schatten-`p` norm. Then `‖P(W(t))‖_{p/L} ≤ (ε +
t) ^ L` for all `t ≥ 0`, and `P(W(T)) = M` forces `T ≥ T_p^* - ε`. At `p = 2 L` the loss is at least
`(1/2) max(0, ‖M‖_F - (ε + t) ^ L)²`. -/
theorem speed_limit {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0∞) (hp : 1 < p) (ε : ℝ) (W : ℝ → Layers h)
    (hW : IsPath W) (hspeed : HasUnitSpeed p W) (hstart : ∀ l, schatten p (Matrix.of (W 0 l)) ≤ ε) :
    (∀ t : ℝ, 0 ≤ t → schatten (p / (L : ℝ≥0∞)) (net (W t)) ≤ (ε + t) ^ L) ∧
    (∀ T : ℝ, 0 ≤ T → net (W T) = M → speedLimit L p M - ε ≤ T) ∧
    (p = 2 * L → ∀ t : ℝ, 0 ≤ t → max 0 (schatten 2 M - (ε + t) ^ L) ^ 2 / 2 ≤ loss M (W t)) := by
  have hL0 : 0 < L := by omega
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hS := speed_of_hasUnitSpeed hp hW hspeed
  have h1 : ∀ t : ℝ, 0 ≤ t → schatten (p / (L : ℝ≥0∞)) (net (W t)) ≤ (ε + t) ^ L := by
    intro t ht
    refine (schatten_net_le hL0 hp0 (W t)).trans ?_
    calc ∏ l, schatten p (lay (W t) l) ≤ ∏ _l : Fin L, (ε + t) :=
          Finset.prod_le_prod₀ (fun l _ => schatten_nonneg _ _) fun l _ => by
            have := hS.schatten_le hp le_rfl ht l
            linarith [hstart l]
      _ = (ε + t) ^ L := by simp
  have hε : 0 ≤ ε := (schatten_nonneg p _).trans (hstart ⟨0, hL0⟩)
  refine ⟨h1, fun T hT hM => ?_, fun hp2 t ht => ?_⟩
  · have h2 := h1 T hT
    rw [hM] at h2
    have h3 := Real.rpow_le_rpow (schatten_nonneg _ _) h2 (show (0 : ℝ) ≤ 1 / L by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_one_div_cancel (by positivity), Real.rpow_one] at h3
    rw [speedLimit]
    linarith
  · have h2 := h1 t ht
    have h3 : p / (L : ℝ≥0∞) = 2 := by
      rw [hp2]; exact ENNReal.mul_div_cancel_right (by simp [hL0.ne']) (ENNReal.natCast_ne_top L)
    rw [h3] at h2
    have h4 := schatten_add_le (p := 2) (by norm_num) (M - net (W t)) (net (W t))
    rw [sub_add_cancel] at h4
    rw [loss]
    have h5 : max 0 (schatten 2 M - (ε + t) ^ L) ≤ schatten 2 (M - net (W t)) :=
      max_le (schatten_nonneg _ _) (by linarith)
    have := pow_le_pow_left₀ (le_max_left _ _) h5 2
    linarith

end SchattenPDeepLinearCriticalExponents
