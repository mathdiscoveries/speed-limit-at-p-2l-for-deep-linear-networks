/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.RateScalar
public import SchattenPDeepLinearCriticalExponents.Lemma9
public import SchattenPDeepLinearCriticalExponents.Unstable

/-!
# The exact rate for aligned balanced starts

Theorem B4 of the written proof, for `L ≥ 2`, `p = 2 L`, a target of rank `r ≥ 2` and aligned
balanced starts `ε w` with all `w_i > 0`, for small `ε > 0`: the largest distance from the straight line
is of the exact order `ε ^ (L/(2L-1))` if the ratios `w_i ^ L / s_i` are not all equal, and at most
of order `ε` if they are equal.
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

theorem sig_pow (hL : 0 < L) {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) : sig L s ^ L = schatten 2 M := by
  have hS0 : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [sig, ← Real.rpow_natCast, ← Real.rpow_mul hS0, ← hM.sq_eq, ← Real.rpow_natCast (schatten 2 M),
    ← Real.rpow_mul (schatten_nonneg _ _)]
  conv_rhs => rw [← Real.rpow_one (schatten 2 M)]
  congr 1
  push_cast
  field_simp

theorem le_of_sq_le {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hcon
  push Not at hcon
  nlinarith

/-- The number `(∑ s_i² c_i ^ (2L)) ^ (1/(2L))`, which is the Schatten-`2L` norm of every layer of
aligned balanced weights with fractions `c_i ≥ 0`. -/
def rho (L : ℕ) (s c : Fin r → ℝ) : ℝ := (∑ i, s i ^ 2 * c i ^ (2 * L)) ^ (1 / (2 * (L : ℝ)))

theorem rho_bounds (hL : 0 < L) {s c : Fin r → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ rho L s c ∧ (∀ b, (∀ i, c i ≤ b) → 0 ≤ b → rho L s c ≤ sig L s * b) ∧
      (∀ b, (∀ i, b ≤ c i) → sig L s * b ≤ rho L s c) := by
  have hS : ∀ x : Fin r → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ ∑ i, s i ^ 2 * x i ^ (2 * L) := fun x hx =>
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hx i) _)
  have hS0 : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h0 : 0 ≤ rho L s c := Real.rpow_nonneg (hS c hc) _
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : ∀ b, 0 ≤ b → sig L s * b = (∑ i, s i ^ 2 * b ^ (2 * L)) ^ (1 / (2 * (L : ℝ))) := fun b hb => by
    rw [← Finset.sum_mul, Real.mul_rpow hS0 (by positivity), ← Real.rpow_natCast b, ← Real.rpow_mul hb, sig]
    congr 1
    conv_lhs => rw [← Real.rpow_one b]
    congr 1
    push_cast
    field_simp
  refine ⟨h0, fun b hb hb0 => ?_, fun b hb => ?_⟩
  · rw [he b hb0]
    exact Real.rpow_le_rpow (hS c hc) (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hc i) (hb i) _) (sq_nonneg _)) (by positivity)
  · rcases le_or_gt b 0 with hb0 | hb0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hS0 _) hb0).trans h0
    · rw [he b hb0.le]
      exact Real.rpow_le_rpow (hS (fun _ => b) fun _ => hb0.le) (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hb0.le (hb i) _) (sq_nonneg _)) (by positivity)

theorem rho_pow (hL : 0 < L) {s c : Fin r → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (rho L s c ^ L) ^ 2 = ∑ i, s i ^ 2 * c i ^ (2 * L) := by
  have hS : 0 ≤ ∑ i, s i ^ 2 * c i ^ (2 * L) := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hc i) _)
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [← pow_mul, rho, ← Real.rpow_natCast, ← Real.rpow_mul hS]
  conv_rhs => rw [← Real.rpow_one (∑ i, s i ^ 2 * c i ^ (2 * L))]
  congr 1
  push_cast
  field_simp

/-- Distances, norms and alignment of aligned balanced weights in terms of their fractions. -/
theorem aligned_facts (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ} (hQ : IsAlignedFrame U V Q)
    {p : ℝ≥0} (hp : p = 2 * L) {v : Fin r → ℝ} (hv : ∀ i, 0 < v i) {c : Fin r → ℝ} (hc : c = modeFraction L s v) :
    (∀ μ : ℝ, schatten 2 (net (diagLayers Q fun _ => v) - μ • M) ^ 2 = ∑ i, s i ^ 2 * (c i ^ L - μ) ^ 2) ∧
    (∀ l, schatten p (lay (diagLayers Q fun _ => v) l) = rho L s c) ∧
    align p M (diagLayers Q fun _ => v) = (∑ i, s i ^ 2 * c i ^ L) / rho L s c ^ L := by
  obtain ⟨hp1, -, hpL⟩ := two_L_facts hL hp
  have hL0 : 0 < L := by omega
  have hs := hM.2.2.2.1
  have hσ : ∀ i, 0 < s i ^ (1 / (L : ℝ)) := fun i => Real.rpow_pos_of_pos (hs i) _
  have hσL : ∀ i, (s i ^ (1 / (L : ℝ))) ^ L = s i := fun i => by
    rw [one_div, Real.rpow_inv_natCast_pow (hs i).le hL0.ne']
  have hvL : ∀ i, v i ^ L = s i * c i ^ L := fun i => by
    rw [hc, modeFraction, div_pow, hσL, mul_div_cancel₀ _ (hs i).ne']
  obtain ⟨h1, h2, h3⟩ := hQ
  have hMe : M = dec (Q (Fin.last L)) s (Q 0) := by rw [h2, h3]; exact hM.2.2.2.2
  have hnet : net (diagLayers Q fun _ => v) = dec (Q (Fin.last L)) (fun i => s i * c i ^ L) (Q 0) := by
    rw [net_diag hL0 h1]
    congr 1; funext i
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hvL]
  have hlay : ∀ l, schatten p (lay (diagLayers Q fun _ => v) l) = rho L s c := by
    intro l
    refine (schatten_lay_diag hp1 h1 (fun i => (hv i).le) l).trans ?_
    rw [rho, hpL]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (2 * (L : ℝ)) = ((2 * L : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_comm 2 L, pow_mul, hvL,
      mul_pow, ← pow_mul]
  refine ⟨fun μ => ?_, hlay, ?_⟩
  · have h4 : net (diagLayers Q fun _ => v) - μ • M = dec (Q (Fin.last L)) (fun i => s i * (c i ^ L - μ)) (Q 0) := by
      have h5 : μ • M = dec (Q (Fin.last L)) (fun i => μ * s i) (Q 0) := by rw [dec_smul, ← hMe]
      rw [hnet, h5, dec, dec, dec, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      congr 3; funext i; ring
    rw [schatten_two, Real.sq_sqrt (frob_self_nonneg _), h4, frob_dec_same (h1 _) (h1 _)]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [align]
    congr 1
    · rw [hnet]
      conv_lhs => rw [hMe]
      rw [frob_dec_same (h1 _) (h1 _)]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.prod_congr rfl fun l _ => hlay l, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The misalignment at the time `t₀` in the proof of Theorem B4. -/
theorem misalign_le {s a : Fin r → ℝ} {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (hms : m ^ 2 = ∑ i, s i ^ 2)
    (hRa : R ^ 2 = ∑ i, s i ^ 2 * a i ^ 2) (ha : ∀ i, 0 ≤ a i) (μ : ℝ) :
    1 - (∑ i, s i ^ 2 * a i) / R / m ≤ (∑ i, s i ^ 2 * (a i - μ) ^ 2) / R ^ 2 := by
  set S₁ := ∑ i, s i ^ 2 * a i with hS₁
  have hS1 : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (ha i)
  have h1 : ∑ i, s i ^ 2 * (a i - μ) ^ 2 = R ^ 2 - 2 * μ * S₁ + μ ^ 2 * m ^ 2 := by
    rw [hRa, hS₁, hms, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : S₁ ^ 2 ≤ R ^ 2 * m ^ 2 := by
    rw [hRa, hms, hS₁]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => s i * a i) s
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    · congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  set x := S₁ / R / m with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : S₁ = x * R * m := by rw [hx]; field_simp
  have hx1 : x ≤ 1 := by
    rw [hxe] at h2
    have h3 : x ^ 2 ≤ 1 := by
      have h4 : 0 < R ^ 2 * m ^ 2 := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith
    nlinarith
  rw [h1, le_div_iff₀ (by positivity), hxe]
  nlinarith [sq_nonneg (x * R - μ * m), mul_nonneg hx0 (sub_nonneg.2 hx1), mul_nonneg (mul_nonneg hx0 (sub_nonneg.2 hx1)) (sq_nonneg R)]

theorem line_shift {m n : ℕ} (hL : 0 < L) {M : Matrix (Fin m) (Fin n) ℝ} (hM : 0 < schatten 2 M) :
    ∃ C > (0 : ℝ), ∀ (A : Matrix (Fin m) (Fin n) ℝ) (x y : ℝ), 0 ≤ x → 0 ≤ y →
      schatten 2 (A - min 1 (x ^ L / schatten 2 M) • M) ≤ schatten 2 (A - min 1 (y ^ L / schatten 2 M) • M) + C * |x - y| := by
  obtain ⟨C, hC, h1⟩ := clip_pow hL hM
  refine ⟨C, hC, fun A x y hx hy => (schatten_two_sub_smul A M _ (min 1 (y ^ L / schatten 2 M))).trans ?_⟩
  refine add_le_add le_rfl ?_
  rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM, sub_mul, min_div_mul hM, min_div_mul hM, abs_sub_comm]
  exact h1 x y hx hy

theorem growthBound_aligned {p : ℝ≥0∞} {W : ℝ → Layers h} {t₀ ρ : ℝ} (hρ : ∀ l, schatten p (lay (W t₀) l) = ρ) (t : ℝ) :
    growthBound p W t₀ t = (t - t₀ + ρ) ^ L := by
  rw [growthBound, Finset.prod_congr rfl fun l _ => by rw [hρ l], Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Theorem B4, the exact rate for aligned balanced starts.** Let `L ≥ 2`, `p = 2 L`, `r = rank M ≥ 2`,
and let `W̄_l = Q_l diag(w) Q_{l-1}ᵀ` with `w_i > 0` be an aligned balanced start. The bounds are for the
supremum over `t ≥ 0` of the distance from the straight line, along every solution of the flow from `ε
W̄`. If `w_i ^ L / s_i` is not the same for all `i`, this supremum lies between `c ε ^ (L/(2L-1))` and `C
ε ^ (L/(2L-1))` with constants `0 < c < C`, for all small `ε > 0`; the lower bound is reached at some time.
If `w_i ^ L / s_i` is the same for all `i`, the supremum is at most `C ε`. The constants do not depend on
the solution. -/
theorem exact_rate {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 2 ≤ r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : p = 2 * L) (w : Fin r → ℝ) (hw : ∀ i, 0 < w i) :
    ((¬ ∀ i j, w i ^ L / s i = w j ^ L / s j) → ∃ c C ε₀ : ℝ, 0 < c ∧ c < C ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h, Flow p M W → W 0 = ε • diagLayers Q (fun _ => w) →
        (∃ t : ℝ, 0 ≤ t ∧ c * ε ^ ((L : ℝ) / (2 * L - 1)) ≤ lineDist M W t) ∧
        ∀ t : ℝ, 0 ≤ t → lineDist M W t ≤ C * ε ^ ((L : ℝ) / (2 * L - 1))) ∧
    ((∀ i j, w i ^ L / s i = w j ^ L / s j) → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h, Flow p M W → W 0 = ε • diagLayers Q (fun _ => w) →
        ∀ t : ℝ, 0 ≤ t → lineDist M W t ≤ C * ε) := by
  obtain ⟨hp1, -, hpL⟩ := two_L_facts hL hp
  have hL0 : 0 < L := by omega
  have hr0 : 0 < r := by omega
  have hs := hM.2.2.2.1
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans (coe_gt hp1)).ne'
  have hM0 : M ≠ 0 := hM.ne_zero hr0
  set m := schatten 2 M with hm
  have hm0 : 0 < m := schatten_pos (by norm_num) hM0
  have hms : m ^ 2 = ∑ i, s i ^ 2 := hM.sq_eq
  set σ := sig L s with hσdef
  have hσ : 0 < σ := sig_pos hr0 hs
  have hσm : σ ^ L = m := sig_pow hL0 hM
  have hσi : ∀ i, 0 < s i ^ (1 / (L : ℝ)) := fun i => Real.rpow_pos_of_pos (hs i) _
  have hσL : ∀ i, (s i ^ (1 / (L : ℝ))) ^ L = s i := fun i => by
    rw [one_div, Real.rpow_inv_natCast_pow (hs i).le hL0.ne']
  set z : Fin r → ℝ := fun i => w i / s i ^ (1 / (L : ℝ)) with hzdef
  have hz : ∀ i, 0 < z i := fun i => div_pos (hw i) (hσi i)
  have hzL : ∀ i, z i ^ L = w i ^ L / s i := fun i => by simp only [hzdef]; rw [div_pow, hσL]
  obtain ⟨C₁, hC₁, hshift⟩ := line_shift hL0 (M := M) hm0
  have hsmul : ∀ ε : ℝ, ε • diagLayers Q (fun _ => w) = diagLayers Q fun _ => ε • w := fun ε => by
    have h1 := (diagLin Q).map_smul ε fun _ => w
    rw [diagLin_apply, diagLin_apply] at h1
    rw [← h1]; rfl
  have : Nonempty (Fin r) := ⟨⟨0, hr0⟩⟩
  obtain ⟨i₁, h1⟩ := Finite.exists_max z
  obtain ⟨i₂, h2⟩ := Finite.exists_min z
  constructor
  · intro hne
    have hz12 : z i₂ < z i₁ := by
      by_contra hcon
      push Not at hcon
      refine hne fun i j => ?_
      have h3 : ∀ i, z i = z i₁ := fun i => le_antisymm (h1 i) (hcon.trans (h2 i))
      rw [← hzL, ← hzL, h3 i, h3 j]
    have hi12 : i₂ ≠ i₁ := fun h => hz12.ne (by rw [h])
    obtain ⟨C, hC, d, hd, hev⟩ := rate_scalar hL hpL hs hz h1 h2
    replace hd := hd hz12
    set β : ℝ := (L : ℝ) / (2 * L - 1) with hβ
    -- constants
    set S₀ : ℝ := s i₁ ^ 2 * (1 / 2) ^ (2 * L) with hS₀
    have hS₀0 : 0 < S₀ := mul_pos (pow_pos (hs i₁) 2) (by positivity)
    set c₀ : ℝ := min (s i₁) (s i₂) * ((1 / 2) ^ (L - 1) * d) / 2 with hc₀
    have hc₀0 : 0 < c₀ := by have := lt_min (hs i₁) (hs i₂); positivity
    set C₂ : ℝ := C₁ * (σ * C) with hC₂
    have hC₂0 : 0 < C₂ := by positivity
    set C₃ : ℝ := √(2 * (C₂ ^ 2 / S₀)) * m with hC₃
    have hC₃0 : 0 ≤ C₃ := by positivity
    obtain ⟨ε₀, hε₀, hall⟩ := exists_eps ((eventually_small hL0 hs w).and hev)
    refine ⟨c₀, C₂ + C₃ + c₀, ε₀, hc₀0, by linarith, hε₀, fun ε hε W hW hW0 => ?_⟩
    obtain ⟨e1, e2⟩ := hall ε hε
    have hε0 := hε.1
    have hεβ : 0 < ε ^ β := Real.rpow_pos_of_pos hε0 _
    obtain ⟨u, hu1, hu2⟩ := exists_aligned hL hp1 (frame_of_aligned hM hQ) (ε • w)
    have hu : IsAlignedSolution p M Q ε w u := ⟨hu1, hu2⟩
    have hc := hu.isFrac hL hM hQ hp1 hw hε0 e1
    obtain ⟨t₀, ht₀, h3, h4, h5⟩ := e2 _ hc fun i => by rw [hu2]; exact frac_start i
    have hWu := unique_before_completion hL hr0 M U s V hM Q hQ p hp w hw ε hε0 e1 u W hu hW hW0 t₀
      fun t ht i => ((h4 t ⟨ht.1, ht.2.le⟩ i).1).trans_lt (by norm_num)
    have hupos : ∀ t, 0 ≤ t → ∀ i, 0 < u t i := fun t ht i => by
      have := hc.pos t ht i
      rw [modeFraction] at this
      exact (div_pos_iff_of_pos_right (hσi i)).1 this
    -- all fractions are close to the line
    have hB : ∀ t ∈ Icc 0 t₀, ∑ i, s i ^ 2 * (modeFraction L s (u t) i ^ L - min 1 (t ^ L / m)) ^ 2 ≤ (C₂ * ε ^ β) ^ 2 := by
      intro t ht
      have h6 : ∀ i, |modeFraction L s (u t) i ^ L - min 1 (t ^ L / m)| * m ≤ C₂ * ε ^ β := by
        intro i
        set x := modeFraction L s (u t) i
        have hx0 : 0 < x := hc.pos t ht.1 i
        have hx1 : x ≤ 1 := hc.le t ht.1 i
        have h7 : x ^ L = min 1 ((σ * x) ^ L / m) := by
          rw [mul_pow, hσm, mul_div_cancel_left₀ _ hm0.ne', min_eq_right (pow_le_one₀ hx0.le hx1)]
        have h8 := hshift 0 (σ * x) t (by positivity) ht.1
        obtain ⟨C', hC', hcl⟩ := clip_pow hL0 hm0
        -- use the shift bound on multiples of the target
        have h9 := hshift (min 1 (t ^ L / m) • M) (σ * x) t (by positivity) ht.1
        rw [sub_self, schatten_zero (by norm_num), zero_add, ← sub_smul, schatten_two, frob_smul_left, frob_smul_right,
          ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs, ← schatten_two, ← h7, abs_sub_comm] at h9
        refine h9.trans ?_
        have h10 : |σ * x - t| = σ * |x - t / σ| := by
          rw [← abs_of_pos hσ, ← abs_mul, abs_of_pos hσ, mul_sub, mul_div_cancel₀ _ hσ.ne']
        rw [h10, hC₂]
        calc C₁ * (σ * |x - t / σ|) ≤ C₁ * (σ * (C * ε ^ β)) := by
              have := (h4 t ht i).2
              gcongr
          _ = _ := by ring
      calc _ ≤ ∑ i, s i ^ 2 * ((C₂ * ε ^ β) ^ 2 / m ^ 2) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [le_div_iff₀ (by positivity), ← sq_abs, ← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (h6 i) 2
        _ = _ := by rw [← Finset.sum_mul, ← hms]; field_simp
    have hfacts := fun t (ht : t ∈ Icc 0 t₀) => aligned_facts hL hM hQ hp (hupos t ht.1) rfl
    have hline : ∀ t ∈ Icc 0 t₀, lineDist M W t ^ 2 =
        ∑ i, s i ^ 2 * (modeFraction L s (u t) i ^ L - min 1 (t ^ L / m)) ^ 2 := fun t ht => by
      rw [lineDist, hWu t ht]
      exact (hfacts t ht).1 _
    have hmem : t₀ ∈ Icc 0 t₀ := ⟨ht₀, le_rfl⟩
    refine ⟨⟨t₀, ht₀, ?_⟩, fun t ht => ?_⟩
    · -- the lower bound at `t₀`
      set a : Fin r → ℝ := fun i => modeFraction L s (u t₀) i ^ L with ha
      set μ := min 1 (t₀ ^ L / m) with hμ
      have h6 : ∀ i, s i * |a i - μ| ≤ lineDist M W t₀ := by
        intro i
        refine le_of_sq_le ?_ (schatten_nonneg _ _)
        rw [hline t₀ hmem, mul_pow, sq_abs]
        exact Finset.single_le_sum (f := fun i => s i ^ 2 * (a i - μ) ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
      have h7 : (1 / 2) ^ (L - 1) * (d * ε ^ β) ≤ a i₁ - a i₂ := by
        have h8 := hc.pos t₀ ht₀ i₂
        have h9 : modeFraction L s (u t₀) i₂ ≤ modeFraction L s (u t₀) i₁ := by linarith [mul_pos hd hεβ]
        have h10 : ∀ x : ℝ, x ^ L = x ^ (L - 1) * x := fun x => by rw [← pow_succ, Nat.sub_add_cancel hL0]
        have h11 : a i₂ ≤ modeFraction L s (u t₀) i₁ ^ (L - 1) * modeFraction L s (u t₀) i₂ := by
          simp only [ha]; rw [h10]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h8.le h9 _) h8.le
        have h12 : a i₁ = modeFraction L s (u t₀) i₁ ^ (L - 1) * modeFraction L s (u t₀) i₁ := h10 _
        rw [h12]
        rw [h3] at h11 h5 ⊢
        nlinarith [mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ (1 / 2) ^ (L - 1) by positivity)]
      set q := min (s i₁) (s i₂) with hq
      have hq0 : 0 < q := lt_min (hs i₁) (hs i₂)
      have h8 : q * |a i₁ - μ| ≤ lineDist M W t₀ :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (h6 i₁)
      have h9 : q * |a i₂ - μ| ≤ lineDist M W t₀ :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans (h6 i₂)
      have h10 : a i₁ - a i₂ ≤ |a i₁ - μ| + |a i₂ - μ| := by
        have e3 := le_abs_self (a i₁ - μ)
        have e4 := neg_abs_le (a i₂ - μ)
        linarith
      have h11 := mul_le_mul_of_nonneg_left (h7.trans h10) hq0.le
      calc c₀ * ε ^ β = q * ((1 / 2) ^ (L - 1) * (d * ε ^ β)) / 2 := by rw [hc₀]; ring
        _ ≤ _ := by linarith
    · have hfin : lineDist M W t ≤ (C₂ + C₃) * ε ^ β := by
        rcases le_total t t₀ with h6 | h6
        · have h7 : lineDist M W t ≤ C₂ * ε ^ β := by
            refine le_of_sq_le ?_ (by positivity)
            rw [hline t ⟨ht, h6⟩]; exact hB t ⟨ht, h6⟩
          nlinarith [mul_nonneg hC₃0 hεβ.le]
        · obtain ⟨f1, f2, f3⟩ := hfacts t₀ hmem
          set x := modeFraction L s (u t₀) with hx
          have hx0 : ∀ i, 0 ≤ x i := fun i => (hc.pos t₀ ht₀ i).le
          set ρ := rho L s x with hρ
          obtain ⟨r1, r2, r3⟩ := rho_bounds hL0 (s := s) hx0
          have hR := rho_pow hL0 (s := s) hx0
          have hRS : S₀ ≤ (ρ ^ L) ^ 2 := by
            rw [hR]
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => s i ^ 2 * x i ^ (2 * L))
              (fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hx0 i) _)) (Finset.mem_univ i₁))
            rw [h3]
          have hρL : 0 < ρ ^ L := by
            refine lt_of_le_of_ne (pow_nonneg r1 L) fun h0 => ?_
            rw [← h0] at hRS
            linarith [show ((0 : ℝ)) ^ 2 = 0 by norm_num]
          have hWe : W t₀ = diagLayers Q fun _ => u t₀ := hWu t₀ hmem
          have hlay : ∀ l, schatten p (lay (W t₀) l) = ρ := fun l => by rw [hWe]; exact f2 l
          have hρ0 : 0 < ρ := lt_of_le_of_ne r1 fun h0 => by
            rw [← h0, zero_pow hL0.ne'] at hρL; exact lt_irrefl _ hρL
          have hcert := certificate_all hL hM0 hp hW ht₀ (fun l h0 => by
            have h7 := hlay l
            have h8 : lay (W t₀) l = 0 := h0
            rw [h8, schatten_zero hp0] at h7
            exact hρ0.ne h7) (by
            rw [growthBound_aligned hlay, sub_self, zero_add, ← hm, ← hσm]
            refine pow_le_pow_left₀ r1 ((r2 1 (fun i => hc.le t₀ ht₀ i) zero_le_one).trans (by rw [mul_one])) L) h6
          rw [growthBound_aligned hlay, hWe, f3] at hcert
          have hmis := misalign_le (s := s) (a := fun i => x i ^ L) hm0 hρL hms (by
            rw [hR]; exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm L 2]) (fun i => pow_nonneg (hx0 i) L)
            (min 1 (t₀ ^ L / m))
          have h7 : 1 - (∑ i, s i ^ 2 * x i ^ L) / ρ ^ L / m ≤ C₂ ^ 2 / S₀ * (ε ^ β) ^ 2 := by
            refine hmis.trans ((div_le_div₀ (by positivity) (hB t₀ hmem) hS₀0 hRS).trans (le_of_eq ?_))
            rw [mul_pow]; ring
          have h8 : √(2 * (1 - (∑ i, s i ^ 2 * x i ^ L) / ρ ^ L / m)) * m ≤ C₃ * ε ^ β := by
            have h9 : √(2 * (1 - (∑ i, s i ^ 2 * x i ^ L) / ρ ^ L / m)) ≤ √(2 * (C₂ ^ 2 / S₀)) * ε ^ β := by
              have h13 : √(2 * (C₂ ^ 2 / S₀)) * ε ^ β = √(2 * (C₂ ^ 2 / S₀) * (ε ^ β) ^ 2) := by
                rw [Real.sqrt_mul (show 0 ≤ 2 * (C₂ ^ 2 / S₀) by positivity) ((ε ^ β) ^ 2), Real.sqrt_sq hεβ.le]
              rw [h13]
              refine Real.sqrt_le_sqrt (le_trans (mul_le_mul_of_nonneg_left h7 zero_le_two) (le_of_eq (by ring)))
            calc _ ≤ √(2 * (C₂ ^ 2 / S₀)) * ε ^ β * m := mul_le_mul_of_nonneg_right h9 hm0.le
              _ = _ := by rw [hC₃]; ring
          have h10 : |ρ - t₀| ≤ σ * (C * ε ^ β) := by
            have h11 := fun i => abs_le.1 (h4 t₀ hmem i).2
            have h12 := r2 (t₀ / σ + C * ε ^ β) (fun i => by linarith [(h11 i).2]) (by positivity)
            have h13 := r3 (t₀ / σ - C * ε ^ β) (fun i => by linarith [(h11 i).1])
            rw [mul_add, mul_div_cancel₀ _ hσ.ne'] at h12
            rw [mul_sub, mul_div_cancel₀ _ hσ.ne'] at h13
            rw [abs_le]
            constructor <;> linarith
          have h11 := hshift (net (W t)) t (t - t₀ + ρ) ht (by linarith)
          have h12 : |t - (t - t₀ + ρ)| = |ρ - t₀| := by rw [abs_sub_comm]; congr 1; ring
          rw [h12] at h11
          change schatten 2 (net (W t) - min 1 (t ^ L / m) • M) ≤ _
          refine h11.trans ((add_le_add (hcert.trans h8) (mul_le_mul_of_nonneg_left h10 hC₁.le)).trans (le_of_eq ?_))
          rw [hC₂]; ring
      exact hfin.trans (mul_le_mul_of_nonneg_right (by linarith) hεβ.le)
  · intro heq
    have h3 : ∀ i, z i = z i₁ := fun i => by
      have h4 : z i ^ L = z i₁ ^ L := by rw [hzL, hzL]; exact heq i i₁
      exact (pow_left_inj₀ (hz i).le (hz i₁).le hL0.ne').1 h4
    set z₁ := z i₁ with hz₁
    have hz₁0 : 0 < z₁ := hz i₁
    refine ⟨C₁ * (σ * z₁), 1 / z₁, by positivity, by positivity, fun ε hε W hW hW0 t ht => ?_⟩
    have hε0 := hε.1
    have hεz : ε * z₁ < 1 := by have := hε.2; rwa [lt_div_iff₀ hz₁0] at this
    have hv : ∀ i, 0 < (ε • w) i := fun i => mul_pos hε0 (hw i)
    have hfr : modeFraction L s (ε • w) = fun _ => ε * z₁ := funext fun i => by
      rw [frac_start, ← h3 i]
    obtain ⟨f1, f2, f3⟩ := aligned_facts hL hM hQ hp hv rfl
    rw [hfr] at f2 f3
    have hx0 : 0 < ε * z₁ := mul_pos hε0 hz₁0
    obtain ⟨r1, r2, r3⟩ := rho_bounds hL0 (s := s) (c := fun _ => ε * z₁) fun _ => hx0.le
    have hρ : rho L s (fun _ => ε * z₁) = σ * (ε * z₁) :=
      le_antisymm (r2 _ (fun _ => le_rfl) hx0.le) (r3 _ fun _ => le_rfl)
    rw [hρ] at f2 f3
    have hW0' : W 0 = diagLayers Q fun _ => ε • w := hW0.trans (hsmul ε)
    have hal : align p M (W 0) = m := by
      rw [hW0', f3, ← Finset.sum_mul, ← hms, mul_pow σ, hσm]
      have := (pow_pos hx0 L).ne'
      field_simp
    have hlay : ∀ l, schatten p (lay (W 0) l) = σ * (ε * z₁) := fun l => by rw [hW0']; exact f2 l
    have hcert := certificate_all hL hM0 hp hW le_rfl (fun l h0 => by
      have h7 := hlay l
      have h8 : lay (W 0) l = 0 := h0
      rw [h8, schatten_zero hp0] at h7
      exact (mul_pos hσ hx0).ne h7) (by
      rw [growthBound_aligned hlay, sub_self, zero_add, ← hm, ← hσm]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hσ.le hεz.le) L) ht
    rw [growthBound_aligned hlay, hal, ← hm, div_self hm0.ne', sub_self, mul_zero, Real.sqrt_zero, zero_mul, sub_zero] at hcert
    have h11 := hshift (net (W t)) t (t + σ * (ε * z₁)) ht (by positivity)
    have h12 : |t - (t + σ * (ε * z₁))| = σ * (ε * z₁) := by
      rw [sub_add_cancel_left, abs_neg, abs_of_pos (mul_pos hσ hx0)]
    rw [h12] at h11
    change schatten 2 (net (W t) - min 1 (t ^ L / m) • M) ≤ _
    refine h11.trans ((add_le_add hcert le_rfl).trans (le_of_eq ?_))
    ring

end

end SchattenPDeepLinearCriticalExponents
