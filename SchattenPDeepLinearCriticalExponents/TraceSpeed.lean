/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.SpeedLimit

/-!
# Unit speed in the trace norm

The speed bound for `p = 1`, for paths whose layers move with speed at most one in the trace norm. It is
the limit `p → 1` of the bound for `1 < p < ∞`, because `‖A‖_p ≤ ‖A‖_1` for these `p`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenPDeepLinearCriticalExponents

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {m n : ℕ}

/-- The exponents `1 + 1/(k+1)`, which decrease to `1`. -/
def nearOne (k : ℕ) : ℝ≥0 := 1 + 1 / ((k : ℝ≥0) + 1)

theorem one_lt_nearOne (k : ℕ) : 1 < nearOne k := lt_add_of_pos_right _ (by positivity)

theorem tendsto_nearOne : Tendsto (fun k => (nearOne k : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1
  rw [add_zero] at h1
  refine h1.congr fun k => ?_
  simp [nearOne]

theorem schatten_nn {p : ℝ≥0} (A : Matrix (Fin m) (Fin n) ℝ) :
    schatten p A = (∑ i : Fin n, sval A i ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
  rw [schatten, ite_eq_right ENNReal.coe_ne_top, toReal_nn]

theorem schatten_one_eq (A : Matrix (Fin m) (Fin n) ℝ) : schatten 1 A = ∑ i : Fin n, sval A i := by
  rw [schatten, ite_eq_right ENNReal.one_ne_top]; simp

/-- Passes norm bounds to the limit `p → 1` along converging matrices. -/
theorem tendsto_schatten_one {A : ℕ → Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hA : Tendsto A atTop (𝓝 B)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k => schatten (nearOne (φ k)) (A k)) atTop (𝓝 (schatten 1 B)) := by
  have hp := tendsto_nearOne.comp hφ
  have h1 : Tendsto (fun k => ∑ i : Fin n, sval (A k) i ^ (nearOne (φ k) : ℝ)) atTop (𝓝 (∑ i : Fin n, sval B i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h2 := (((continuous_sval (i : ℕ)).tendsto B).comp hA).rpow hp (Or.inr one_pos)
    rw [Real.rpow_one] at h2
    exact h2
  have h3 : Tendsto (fun k => 1 / (nearOne (φ k) : ℝ)) atTop (𝓝 (1 / 1)) := tendsto_const_nhds.div hp one_ne_zero
  have h4 := h1.rpow h3 (Or.inr (by norm_num))
  rw [div_one, Real.rpow_one] at h4
  rw [schatten_one_eq]
  exact h4.congr fun k => (schatten_nn _).symm

/-- Turns unit speed in the trace norm into unit speed for `p > 1`. -/
theorem schatten_le_one {p : ℝ≥0} (hp : 1 < p) (A : Matrix (Fin m) (Fin n) ℝ) : schatten p A ≤ schatten 1 A := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hS : 0 ≤ schatten 1 A := schatten_nonneg _ _
  have h1 : ∑ i : Fin n, sval A i ^ (p : ℝ) ≤ schatten 1 A ^ (p : ℝ) := by
    calc ∑ i : Fin n, sval A i ^ (p : ℝ) ≤ ∑ i : Fin n, sval A i * schatten 1 A ^ ((p : ℝ) - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h2 : sval A i ^ (p : ℝ) = sval A i * sval A i ^ ((p : ℝ) - 1) := by
            rw [← Real.rpow_one_add' (sval_nonneg A i) (by linarith)]; congr 1; ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sval_nonneg A i)
            (sval_le_schatten one_ne_zero A i) (by linarith)) (sval_nonneg A i)
      _ = schatten 1 A * schatten 1 A ^ ((p : ℝ) - 1) := by rw [← Finset.sum_mul, ← schatten_one_eq]
      _ = schatten 1 A ^ (p : ℝ) := by
          rw [← Real.rpow_one_add' hS (by linarith)]; congr 1; ring
  rw [schatten_nn]
  calc _ ≤ (schatten 1 A ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (sum_rpow_nonneg (fun i : Fin n => sval_nonneg A i) _) h1 (by positivity)
    _ = schatten 1 A := by rw [← Real.rpow_mul hS, mul_one_div_cancel hp0.ne', Real.rpow_one]

theorem schatten_one_add_le (X Y : Matrix (Fin m) (Fin n) ℝ) : schatten 1 (X + Y) ≤ schatten 1 X + schatten 1 Y :=
  le_of_tendsto_of_tendsto' (tendsto_schatten_one tendsto_const_nhds tendsto_id)
    ((tendsto_schatten_one tendsto_const_nhds tendsto_id).add (tendsto_schatten_one tendsto_const_nhds tendsto_id))
    fun k => schatten_add_le (coe_gt (one_lt_nearOne k)) X Y

theorem speed_one_of_hasUnitSpeed {W : ℝ → Layers h} (hW : IsPath W) (hs : HasUnitSpeed 1 W) : Speed 1 W := by
  intro s t h0 hst l
  refine le_of_tendsto' (tendsto_schatten_one tendsto_const_nhds tendsto_id) fun k => ?_
  have hk := one_lt_nearOne k
  exact speed_of_hasUnitSpeed (coe_gt hk) hW (by
    filter_upwards [hs] with τ hτ l using (schatten_le_one hk _).trans (hτ l)) s t h0 hst l

/-- Every layer grows at most at unit speed, for all `p ≥ 1`. -/
theorem schatten_le_of_unitSpeed {p : ℝ≥0∞} (hp : 1 ≤ p) {W : ℝ → Layers h} (hW : IsPath W) (hs : HasUnitSpeed p W)
    {t : ℝ} (ht : 0 ≤ t) (l : Fin L) : schatten p (lay (W t) l) ≤ t + schatten p (lay (W 0) l) := by
  rcases hp.eq_or_lt with rfl | hp
  · have h1 := schatten_one_add_le (lay (W t) l - lay (W 0) l) (lay (W 0) l)
    rw [sub_add_cancel] at h1
    linarith [speed_one_of_hasUnitSpeed hW hs 0 t le_rfl ht l]
  · have := (speed_of_hasUnitSpeed hp hW hs).schatten_le hp le_rfl ht l
    linarith

/-- The product bound of the background section for all `p ≥ 1`. -/
theorem net_le_of_unitSpeed (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 ≤ p) {W : ℝ → Layers h} (hW : IsPath W)
    (hs : HasUnitSpeed p W) {ε : ℝ} (h0 : ∀ l, schatten p (lay (W 0) l) ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    schatten (p / (L : ℝ≥0∞)) (net (W t)) ≤ (ε + t) ^ L := by
  refine (schatten_net_le hL (zero_lt_one.trans_le hp).ne' (W t)).trans ?_
  calc ∏ l, schatten p (lay (W t) l) ≤ ∏ _l : Fin L, (ε + t) :=
        Finset.prod_le_prod₀ (fun l _ => schatten_nonneg _ _) fun l _ => by
          linarith [schatten_le_of_unitSpeed hp hW hs ht l, h0 l]
    _ = (ε + t) ^ L := by simp

/-- The speed limit for all `p ≥ 1`. -/
theorem speedLimit_le_of_hit (hL : 0 < L) {p : ℝ≥0∞} (hp : 1 ≤ p) {W : ℝ → Layers h} (hW : IsPath W)
    (hs : HasUnitSpeed p W) {ε : ℝ} (h0 : ∀ l, schatten p (lay (W 0) l) ≤ ε)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {T : ℝ} (hT : 0 ≤ T) (hM : net (W T) = M) :
    speedLimit L p M - ε ≤ T := by
  have hε : 0 ≤ ε := (schatten_nonneg p _).trans (h0 ⟨0, hL⟩)
  have h2 := net_le_of_unitSpeed hL hp hW hs h0 hT
  rw [hM] at h2
  have h3 := Real.rpow_le_rpow (schatten_nonneg _ _) h2 (show (0 : ℝ) ≤ 1 / L by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_one_div_cancel (by exact_mod_cast hL.ne'),
    Real.rpow_one] at h3
  rw [speedLimit]
  linarith

end SchattenPDeepLinearCriticalExponents
