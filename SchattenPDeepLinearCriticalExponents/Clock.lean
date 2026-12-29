/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.AlignedUnique
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The common clock of aligned balanced solutions

The scalar system (7.2) of the written proof in the fractions `c_i`, for `L ≥ 1`, `p > 1` and
positive singular values `s_i`. If `P` is a primitive of the clock rate on `(0, 1)`, then `d/dt
P(c_i) = s_i ^ κ / N` at almost every time at which mode `i` is incomplete, with a normalisation `N`
common to all modes.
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

/-- The factor `s_i * (s_i ^ (1/L)) ^ (L - 1)`, which is `s_i ^ (2 - 1/L)`. -/
def amp (L : ℕ) (s : Fin r → ℝ) (i : Fin r) : ℝ := s i * (s i ^ (1 / (L : ℝ))) ^ (L - 1)

/-- The normalisation in terms of the fractions. -/
def nfrac (L : ℕ) (p : ℝ) (s c : Fin r → ℝ) : ℝ := nrm p fun i => amp L s i * (c i ^ (L - 1) * (1 - c i ^ L))

/-- Curves of fractions `c_i` in `(0, 1]` that solve the scalar system (7.2) of the written proof: they are
nondecreasing and absolutely continuous, and at almost every time each incomplete fraction moves with speed
`s_i ^ κ (c_i ^ (L-1) (1 - c_i ^ L)) ^ (1/(p-1)) / N`, where `N` is the common normalisation. -/
structure IsFrac (L : ℕ) (p : ℝ) (s : Fin r → ℝ) (c : ℝ → Fin r → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → ∀ i, 0 < c t i
  le : ∀ t, 0 ≤ t → ∀ i, c t i ≤ 1
  mono : ∀ a b, 0 ≤ a → a ≤ b → ∀ i, c a i ≤ c b i
  ac : ∀ i, IsAC fun t => c t i
  ode : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ i, c t i < 1 → HasDerivAt (fun τ => c τ i)
    ((nfrac L p s (c t))⁻¹ * s i ^ orderExponent L p * (c t i ^ (L - 1) * (1 - c t i ^ L)) ^ (1 / (p - 1))) t

theorem amp_pos {s : Fin r → ℝ} {i : Fin r} (hs : 0 < s i) : 0 < amp L s i :=
  mul_pos hs (pow_pos (Real.rpow_pos_of_pos hs _) _)

theorem gam_frac (hL : 0 < L) {s u : Fin r → ℝ} {i : Fin r} (hs : 0 < s i) :
    gam L s u i = amp L s i * (modeFraction L s u i ^ (L - 1) * (1 - modeFraction L s u i ^ L)) := by
  have hσ : 0 < s i ^ (1 / (L : ℝ)) := Real.rpow_pos_of_pos hs _
  have hσL : (s i ^ (1 / (L : ℝ))) ^ L = s i := by rw [one_div, Real.rpow_inv_natCast_pow hs.le hL.ne']
  rw [gam, amp, modeFraction, div_pow, div_pow, hσL]
  field_simp

theorem speed_const (hL : 0 < L) {p : ℝ} (hp : 1 < p) {s : Fin r → ℝ} {i : Fin r} (hs : 0 < s i) :
    amp L s i ^ (1 / (p - 1)) / s i ^ (1 / (L : ℝ)) = s i ^ orderExponent L p := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hp' : 0 < p - 1 := by linarith
  have h1 : amp L s i = s i ^ (1 + (1 / (L : ℝ)) * (L - 1)) := by
    rw [amp, Real.rpow_add hs, Real.rpow_one, Real.rpow_mul hs.le, ← Real.rpow_natCast, Nat.cast_sub hL, Nat.cast_one]
  rw [h1, ← Real.rpow_mul hs.le, ← Real.rpow_sub hs, orderExponent]
  congr 1
  field_simp
  ring

theorem IsAlignedSolution.isFrac (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsAlignedFrame U V Q)
    {p : ℝ≥0} (hp : 1 < p) {w : Fin r → ℝ} (hw : ∀ i, 0 < w i) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ i, (ε * w i) ^ L < s i) {u : ℝ → Fin r → ℝ} (hu : IsAlignedSolution p M Q ε w u) :
    IsFrac L p s fun t => modeFraction L s (u t) := by
  have hL0 : 0 < L := by omega
  have hF := frame_of_aligned hM hQ
  have hs := hM.2.2.2.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hσ : ∀ i, 0 < s i ^ (1 / (L : ℝ)) := fun i => Real.rpow_pos_of_pos (hs i) _
  have hσL : ∀ i, (s i ^ (1 / (L : ℝ))) ^ L = s i := fun i => by
    rw [one_div, Real.rpow_inv_natCast_pow (hs i).le hL0.ne']
  obtain ⟨hb, hm⟩ := aligned_bounds hL hp hs hF hu.1 fun i => by
    rw [hu.2]; exact ⟨mul_pos hε (hw i), hsmall i⟩
  refine ⟨fun t ht i => div_pos (hb t ht i).1 (hσ i), fun t ht i => ?_, fun a b ha hab i => ?_, fun i => ?_, ?_⟩
  · rw [modeFraction, div_le_one (hσ i), ← pow_le_pow_iff_left₀ (hb t ht i).1.le (hσ i).le hL0.ne', hσL]
    exact (hb t ht i).2
  · exact div_le_div_of_nonneg_right (hm a b ha hab i) (hσ i).le
  · have := (IsAC.const (s i ^ (1 / (L : ℝ)))⁻¹).mul (aligned_isAC hL0 hF.1 hu.1.1 i)
    simpa only [modeFraction, div_eq_inv_mul] using this
  · filter_upwards [aligned_ode hL hp hF hu.1, ae_restrict_mem measurableSet_Ici] with t ht ht0 i hi
    obtain ⟨u', h1, -, -, h2⟩ := ht
    have hc : 0 < modeFraction L s (u t) i := div_pos (hb t ht0 i).1 (hσ i)
    have hG : gam L s (u t) = fun i => amp L s i * (modeFraction L s (u t) i ^ (L - 1) *
        (1 - modeFraction L s (u t) i ^ L)) := funext fun i => gam_frac hL0 (hs i)
    have hγ : 0 < modeFraction L s (u t) i ^ (L - 1) * (1 - modeFraction L s (u t) i ^ L) :=
      mul_pos (pow_pos hc _) (sub_pos.2 (pow_lt_one₀ hc.le hi hL0.ne'))
    have h3 : gam L s (u t) ≠ 0 := fun h0 => by
      have h4 : gam L s (u t) i = 0 := congrFun h0 i
      rw [hG] at h4
      exact (mul_pos (amp_pos (hs i)) hγ).ne' h4
    have h5 := (h1 i).div_const (s i ^ (1 / (L : ℝ)))
    rw [h2 h3 i, ph_of_nonneg (gam_nonneg (hb t ht0 i).1 (hb t ht0 i).2)] at h5
    refine HasDerivAt.congr_deriv (show HasDerivAt (fun τ => modeFraction L s (u τ) i) _ t from h5) ?_
    rw [← speed_const hL0 hp1 (hs i), nfrac, ← hG, gam_frac hL0 (hs i), Real.mul_rpow (amp_pos (hs i)).le hγ.le]
    ring

variable {p : ℝ} {s : Fin r → ℝ} {c : ℝ → Fin r → ℝ}

theorem base_pos (hL : 0 < L) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < x ^ (L - 1) * (1 - x ^ L) :=
  mul_pos (pow_pos hx.1 _) (sub_pos.2 (pow_lt_one₀ hx.1.le hx.2 hL.ne'))

theorem clockRate_pos (hL : 0 < L) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < clockRate L p x :=
  Real.rpow_pos_of_pos (base_pos hL hx) _

theorem continuousOn_clockRate (hL : 0 < L) : ContinuousOn (clockRate L p) (Ioo 0 1) := by
  unfold clockRate
  exact ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (base_pos hL hx).ne'

/-- `P` is a primitive of the clock rate on the open interval `(0, 1)`. -/
def IsClock (L : ℕ) (p : ℝ) (P : ℝ → ℝ) : Prop := ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt P (clockRate L p x) x

theorem IsClock.contDiffOn (hL : 0 < L) {P : ℝ → ℝ} (hP : IsClock L p P) : ContDiffOn ℝ 1 P (Ioo 0 1) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (hP x hx).differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
  exact (continuousOn_clockRate hL).congr fun x hx => (hP x hx).deriv

theorem IsClock.strictMonoOn (hL : 0 < L) {P : ℝ → ℝ} (hP : IsClock L p P) : StrictMonoOn P (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (hP.contDiffOn hL).continuousOn fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hP x hx).deriv]
  exact clockRate_pos hL hx

theorem IsFrac.mem (hc : IsFrac L p s c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {i : Fin r} (hb : c b i < 1) :
    c a i ∈ Ioo (0 : ℝ) 1 := ⟨hc.pos a ha i, (hc.mono a b ha hab i).trans_lt hb⟩

theorem IsFrac.ac_clock (hL : 0 < L) (hc : IsFrac L p s c) {P : ℝ → ℝ} (hP : IsClock L p P) {i : Fin r} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : c b i < 1) : AbsolutelyContinuousOnInterval (fun t => P (c t i)) a b := by
  refine ac_comp (g := P) (c := c a i) (d := c b i) hab ((hc.ac i).on ha hab)
    ((hP.contDiffOn hL).mono fun x hx => ⟨(hc.pos a ha i).trans_le hx.1, hx.2.trans_lt hb⟩) fun t ht => ?_
  exact ⟨hc.mono a t ha ht.1 i, hc.mono t b (ha.trans ht.1) ht.2 i⟩

theorem IsFrac.clock_deriv (hL : 0 < L) (hc : IsFrac L p s c) {P : ℝ → ℝ} (hP : IsClock L p P) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ i, c t i < 1 →
      HasDerivAt (fun τ => P (c τ i)) (s i ^ orderExponent L p * (nfrac L p s (c t))⁻¹) t := by
  filter_upwards [hc.ode, ae_restrict_mem measurableSet_Ici] with t ht ht0 i hi
  have hx : c t i ∈ Ioo (0 : ℝ) 1 := ⟨hc.pos t ht0 i, hi⟩
  have h1 := (hP _ hx).comp t (ht i hi)
  refine h1.congr_deriv ?_
  have h2 : clockRate L p (c t i) * (c t i ^ (L - 1) * (1 - c t i ^ L)) ^ (1 / (p - 1)) = 1 := by
    rw [clockRate, ← Real.rpow_add (base_pos hL hx), neg_add_cancel, Real.rpow_zero]
  calc _ = (nfrac L p s (c t))⁻¹ * s i ^ orderExponent L p *
        (clockRate L p (c t i) * (c t i ^ (L - 1) * (1 - c t i ^ L)) ^ (1 / (p - 1))) := by ring
    _ = _ := by rw [h2]; ring

/-- Eliminates the common normalisation from the clocks of two modes. -/
theorem IsFrac.clock_rel (hL : 0 < L) (hs : ∀ i, 0 < s i) (hc : IsFrac L p s c) {P : ℝ → ℝ} (hP : IsClock L p P)
    {i j : Fin r} {t : ℝ} (ht : 0 ≤ t) (hi : c t i < 1) (hj : c t j < 1) :
    (s i ^ orderExponent L p)⁻¹ * (P (c t i) - P (c 0 i)) = (s j ^ orderExponent L p)⁻¹ * (P (c t j) - P (c 0 j)) := by
  have hsi : s i ^ orderExponent L p ≠ 0 := (Real.rpow_pos_of_pos (hs i) _).ne'
  have hsj : s j ^ orderExponent L p ≠ 0 := (Real.rpow_pos_of_pos (hs j) _).ne'
  have h1 := ((hc.ac_clock hL hP le_rfl ht hi).const_mul (s i ^ orderExponent L p)⁻¹).fun_sub
    ((hc.ac_clock hL hP le_rfl ht hj).const_mul (s j ^ orderExponent L p)⁻¹)
  have h2 : ∀ᵐ τ : ℝ, τ ∈ Ioo 0 t → HasDerivAt (fun τ => (s i ^ orderExponent L p)⁻¹ * P (c τ i) -
      (s j ^ orderExponent L p)⁻¹ * P (c τ j)) 0 τ := by
    filter_upwards [ae_Ioo_of_ae (hc.clock_deriv hL hP) le_rfl (b := t)] with τ e1 hτ
    have e2 := e1 hτ i ((hc.mono τ t hτ.1.le hτ.2.le i).trans_lt hi)
    have e3 := e1 hτ j ((hc.mono τ t hτ.1.le hτ.2.le j).trans_lt hj)
    refine ((e2.const_mul _).sub (e3.const_mul _)).congr_deriv ?_
    rw [inv_mul_cancel_left₀ hsi, inv_mul_cancel_left₀ hsj, sub_self]
  have h3 := ac_mono ht h1 (h2.mono fun τ e hτ => ⟨0, e hτ, le_rfl⟩)
  have h4 := ac_anti ht h1 (h2.mono fun τ e hτ => ⟨0, e hτ, le_rfl⟩)
  linarith

/-- An upper bound of the normalisation. -/
def nmax (L : ℕ) (p : ℝ) (s : Fin r → ℝ) : ℝ := nrm p (amp L s)

theorem nfrac_le (hL : 0 < L) (hp : 1 < p) (hs : ∀ i, 0 < s i) {x : Fin r → ℝ} (hx : ∀ i, 0 < x i ∧ x i ≤ 1) :
    nfrac L p s x ≤ nmax L p s := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le) (one_div_nonneg.2 (by linarith))
  have h1 : 0 ≤ x i ^ L := pow_nonneg (hx i).1.le _
  have h2 : x i ^ L ≤ 1 := pow_le_one₀ (hx i).1.le (hx i).2
  have h3 : 0 ≤ x i ^ (L - 1) := pow_nonneg (hx i).1.le _
  have h4 : x i ^ (L - 1) ≤ 1 := pow_le_one₀ (hx i).1.le (hx i).2
  rw [abs_mul, abs_of_nonneg (mul_nonneg h3 (sub_nonneg.2 h2))]
  exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left (sub_nonneg.2 h2) h4).trans (by linarith))

theorem nfrac_pos (hL : 0 < L) (hs : ∀ i, 0 < s i) {x : Fin r → ℝ} {i : Fin r} (hx : x i ∈ Ioo (0 : ℝ) 1) :
    0 < nfrac L p s x :=
  nrm_pos fun h0 => (mul_pos (amp_pos (hs i)) (base_pos hL hx)).ne' (congrFun h0 i)

/-- The growth bound behind `IsFrac.exists_eq`, which finds a time for each level from the initial fraction up
to, but not including, `1`. It is also used in `IsFrac.exists_completion`, which assumes in addition that the
clock integral up to `1` is finite. -/
theorem IsFrac.clock_growth' (hL : 0 < L) (hp : 1 < p) (hs : ∀ i, 0 < s i) (hc : IsFrac L p s c) {P : ℝ → ℝ}
    (hP : IsClock L p P) {i : Fin r} {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (hi : c t i < 1) :
    s i ^ orderExponent L p * (nmax L p s)⁻¹ * (t - a) ≤ P (c t i) - P (c a i) := by
  have h1 := (hc.ac_clock hL hP ha ht hi).fun_sub
    ((LipschitzWith.id.lipschitzOnWith (s := uIcc a t)).absolutelyContinuousOnInterval.const_mul
      (s i ^ orderExponent L p * (nmax L p s)⁻¹))
  have h3 := ac_mono ht h1 (by
    filter_upwards [ae_Ioo_of_ae (hc.clock_deriv hL hP) ha (b := t)] with τ e1 hτ
    have hτ0 := ha.trans hτ.1.le
    have hi' := (hc.mono τ t hτ0 hτ.2.le i).trans_lt hi
    refine ⟨_, (e1 hτ i hi').sub ((hasDerivAt_id τ).const_mul _), ?_⟩
    rw [mul_one, sub_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hs i).le _)
    exact inv_anti₀ (nfrac_pos hL hs ⟨hc.pos τ hτ0 i, hi'⟩)
      (nfrac_le hL hp hs fun j => ⟨hc.pos τ hτ0 j, hc.le τ hτ0 j⟩))
  simp only [id] at h3
  linarith

theorem IsFrac.clock_growth (hL : 0 < L) (hp : 1 < p) (hs : ∀ i, 0 < s i) (hc : IsFrac L p s c) {P : ℝ → ℝ}
    (hP : IsClock L p P) {i : Fin r} {t : ℝ} (ht : 0 ≤ t) (hi : c t i < 1) :
    s i ^ orderExponent L p * (nmax L p s)⁻¹ * t ≤ P (c t i) - P (c 0 i) := by
  have := hc.clock_growth' hL hp hs hP le_rfl ht hi
  rwa [sub_zero] at this

end

end SchattenPDeepLinearCriticalExponents
