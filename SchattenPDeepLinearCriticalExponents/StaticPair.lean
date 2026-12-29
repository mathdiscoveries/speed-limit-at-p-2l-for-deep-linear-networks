/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SchattenPDeepLinearCriticalExponents.LowState

/-!
# Two nearby trapped states

For `p > 2` and positive `s_i`, the estimates at a fixed time for two pairs of matrices near states
of lower rank: the growth rate of the functional that compares them, the improved bound for their
distance as long as the functional is positive, and the sign of the functional for a difference in
the range of the projector.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SchattenPDeepLinearCriticalExponents

variable {m r : ℕ}

theorem frob_mul_diag (s : Fin r → ℝ) (A B : Matrix (Fin m) (Fin r) ℝ) :
    frob A (B * Matrix.diagonal s) = frob (A * Matrix.diagonal s) B := by
  rw [frob_mul_right, Matrix.diagonal_transpose]

theorem le_nF_mul_diag {s : Fin r → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) (hs : ∀ i, s₀ ≤ s i) (z : Matrix (Fin m) (Fin r) ℝ) :
    s₀ * nF z ≤ nF (z * Matrix.diagonal s) := by
  rw [← nF_transpose (z * _), Matrix.transpose_mul, Matrix.diagonal_transpose, ← nF_transpose z]
  exact le_nF_diag_mul _ hs₀.le hs

theorem le_frob_mul_diag {s : Fin r → ℝ} {s₀ : ℝ} (hs : ∀ i, s₀ ≤ s i) (z : Matrix (Fin m) (Fin r) ℝ) :
    s₀ * nF z ^ 2 ≤ frob z (z * Matrix.diagonal s) := by
  rw [nF_sq, frob_eq_sum, frob_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_diagonal]
  nlinarith [mul_self_nonneg (z i j), hs j]

/-- The functional `F` of the pair: `Q` minus a multiple of the squared parts outside the projectors. It takes the place of
`Q` and `ω` in the proof of Lemma 7. Here `α` and `β` are the scaled differences, and the projectors are taken at the first
solution `(a, b)`. -/
def pairF (s : Fin r → ℝ) (μ κ : ℝ) (a b α β : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  frob α (β * Matrix.diagonal s) - κ * (nF (α - Pp μ (b * Matrix.diagonal s) α) ^ 2 +
    nF (β - Pp μ (a * Matrix.diagonal s) β) ^ 2)

section parts

variable {s : Fin r → ℝ} {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : ∀ i, s₀ ≤ s i) (hs₁0 : 0 < s₁) (hs₁ : ∀ i, |s i| ≤ s₁)
  {μ : ℝ} (hμ : 0 < μ)

include hs₁0 hs₁ in
theorem pair_pairing (α β : Matrix (Fin m) (Fin r) ℝ) : frob α (β * Matrix.diagonal s) ≤ s₁ * (nF α * nF β) := by
  have h1 := nF_mul_diag β hs₁
  have h2 := mul_le_mul_of_nonneg_left h1 (nF_nonneg α)
  have h3 := frob_le_nF α (β * Matrix.diagonal s)
  linarith

include hs₁0 hs₁ in
/-- Used with the coercivity (5.3), which only sees the parts in the ranges of the projectors. -/
theorem pair_sizes {a b α β : Matrix (Fin m) (Fin r) ℝ} (hF : 0 < pairF s μ (4 * s₁) a b α β) :
    nF α ^ 2 + nF β ^ 2 ≤ 4 * (nF (Pp μ (b * Matrix.diagonal s) α) ^ 2 + nF (Pp μ (a * Matrix.diagonal s) β) ^ 2) := by
  have hQ := pair_pairing hs₁0 hs₁ α β
  unfold pairF at hF
  have h1 := nF_add (α - Pp μ (b * Matrix.diagonal s) α) (Pp μ (b * Matrix.diagonal s) α)
  have h2 := nF_add (β - Pp μ (a * Matrix.diagonal s) β) (Pp μ (a * Matrix.diagonal s) β)
  rw [sub_add_cancel] at h1 h2
  have hα0 := nF_nonneg α
  have hβ0 := nF_nonneg β
  generalize nF (α - Pp μ (b * Matrix.diagonal s) α) = wa at *
  generalize nF (β - Pp μ (a * Matrix.diagonal s) β) = wb at *
  generalize nF (Pp μ (b * Matrix.diagonal s) α) = xa at *
  generalize nF (Pp μ (a * Matrix.diagonal s) β) = xb at *
  generalize frob α (β * Matrix.diagonal s) = Q at *
  generalize nF α = x at *
  generalize nF β = y at *
  have e1 : s₁ * (4 * (wa ^ 2 + wb ^ 2)) ≤ s₁ * ((x ^ 2 + y ^ 2) / 2) := by
    have : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
    have := mul_le_mul_of_nonneg_left this hs₁0.le
    linarith
  have e2 := le_of_mul_le_mul_left e1 hs₁0
  have e3 : x ^ 2 ≤ 2 * wa ^ 2 + 2 * xa ^ 2 := by
    have := pow_le_pow_left₀ hα0 h1 2; nlinarith [sq_nonneg (wa - xa)]
  have e4 : y ^ 2 ≤ 2 * wb ^ 2 + 2 * xb ^ 2 := by
    have := pow_le_pow_left₀ hβ0 h2 2; nlinarith [sq_nonneg (wb - xb)]
  linarith [sq_nonneg xa, sq_nonneg xb]

include hs₁0 hs₁ in
theorem pair_le (a b α β : Matrix (Fin m) (Fin r) ℝ) :
    pairF s μ (4 * s₁) a b α β ≤ s₁ * (nF α ^ 2 + nF β ^ 2) := by
  have h0 := pair_pairing hs₁0 hs₁ α β
  have h1 : nF α * nF β ≤ nF α ^ 2 + nF β ^ 2 := by
    nlinarith [sq_nonneg (nF α - nF β), sq_nonneg (nF α), sq_nonneg (nF β)]
  have h2 := mul_le_mul_of_nonneg_left h1 hs₁0.le
  have h3 : 0 ≤ 4 * s₁ * (nF (α - Pp μ (b * Matrix.diagonal s) α) ^ 2 +
    nF (β - Pp μ (a * Matrix.diagonal s) β) ^ 2) := by positivity
  unfold pairF
  linarith

theorem improve_scalar {v ρ ε₀ B2 C xa xb Z : ℝ} (hv : 0 ≤ v) (hvρ : v ≤ ρ) (hε : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1) (hB : 0 ≤ B2)
    (hC : 0 ≤ C) (hCρ : C * ρ ≤ 1 / 2) (hερ : ε₀ * (16 * (6 * B2 + C + 1)) ≤ ρ) (hxa : 0 ≤ xa) (hxb : 0 ≤ xb)
    (h : v ^ 2 ≤ 4 * (xa ^ 2 + xb ^ 2)) (h1 : xa ≤ Z) (h2 : xb ≤ Z) (hZ : Z = 2 * B2 * ε₀ + C / 6 * (v + ε₀) ^ 2) :
    v ≤ ρ / 2 := by
  have hZ0 : 0 ≤ Z := hxa.trans h1
  have h3 : v ≤ 3 * Z := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h4 := pow_le_pow_left₀ hxa h1 2
    have h5 := pow_le_pow_left₀ hxb h2 2
    nlinarith [sq_nonneg Z]
  have h6 : 3 * Z ≤ 6 * B2 * ε₀ + C * v ^ 2 + C * ε₀ ^ 2 := by
    have h7 : (v + ε₀) ^ 2 ≤ 2 * v ^ 2 + 2 * ε₀ ^ 2 := by nlinarith [sq_nonneg (v - ε₀)]
    have := mul_le_mul_of_nonneg_left h7 hC
    rw [hZ]; linarith
  have h7 : C * v ^ 2 ≤ v / 2 := by
    have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hvρ hC).trans hCρ) hv
    linarith
  have h8 : C * ε₀ ^ 2 ≤ C * ε₀ := mul_le_mul_of_nonneg_left (by nlinarith) hC
  have h9 : 0 ≤ ε₀ * (6 * B2 + C) := by positivity
  linarith

include hs₁0 hs₁ hμ in
theorem pair_projection {R : ℝ} (hR : 0 ≤ R) {c c' x x' y y' : Matrix (Fin m) (Fin r) ℝ} (hc : LowState s μ R c)
    (hc' : LowState s μ R c') {ε₀ v : ℝ} (hx : nF (x - c) ≤ ε₀) (hy : nF (y - c) ≤ ε₀) (hx' : nF (x' - c') ≤ ε₀)
    (hy' : nF (y' - c') ≤ ε₀) (hv : nF (y - y') ≤ v) : nF (Pp μ (y * Matrix.diagonal s) (x - x')) ≤
      2 * projB m r ^ 2 * ε₀ + 12 * projK r μ ^ 2 * R * s₁ ^ 2 / 6 * (v + ε₀) ^ 2 := by
  have hε : 0 ≤ ε₀ := (nF_nonneg _).trans hx
  have hv0 : 0 ≤ v := (nF_nonneg _).trans hv
  have hK0 := projK_nonneg r hμ
  have q1 := hc.proj_state hμ hs₁ hs₁0.le hR hx hy (y * Matrix.diagonal s)
  have q2 := hc'.proj_state hμ hs₁ hs₁0.le hR hx' hy' (y * Matrix.diagonal s)
  rw [sub_self, nF_zero, zero_add] at q1
  have q3 : nF (y * Matrix.diagonal s - y' * Matrix.diagonal s) ≤ s₁ * v := by
    rw [← Matrix.sub_mul]; exact (nF_mul_diag _ hs₁).trans (mul_le_mul_of_nonneg_left hv hs₁0.le)
  have q0 := nF_nonneg (y * Matrix.diagonal s - y' * Matrix.diagonal s)
  rw [Pp_sub]
  refine (nF_sub _ _).trans ((add_le_add q1 q2).trans ?_)
  generalize nF (y * Matrix.diagonal s - y' * Matrix.diagonal s) = w at *
  have hKR : 0 ≤ projK r μ ^ 2 * R := by positivity
  have q4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg q0 (mul_nonneg hs₁0.le hε))
    (add_le_add q3 (le_refl (s₁ * ε₀))) 2) hKR
  have q5 : projK r μ ^ 2 * R * (s₁ * ε₀) ^ 2 ≤ projK r μ ^ 2 * R * (s₁ * v + s₁ * ε₀) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 2) hKR
  calc _ ≤ (projB m r ^ 2 * ε₀ + projK r μ ^ 2 * R * (s₁ * v + s₁ * ε₀) ^ 2) +
        (projB m r ^ 2 * ε₀ + projK r μ ^ 2 * R * (s₁ * v + s₁ * ε₀) ^ 2) := by linarith
    _ = _ := by ring

theorem growth_scalar {s₀ s₁ η Cc C1 ε₀ C na nb xa xb py px Gx Gy : ℝ} (hη : 0 < η) (hs₀ : 0 < s₀)
    (hη1 : η * (32 * Cc * s₁ ^ 2) ≤ s₀ ^ 2) (hη2 : η * (16 * C) ≤ s₀ ^ 2) (hε : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1)
    (hε2 : ε₀ * (32 * C1 ^ 2 + 1) ≤ s₀ ^ 2) (hX : na ^ 2 + nb ^ 2 ≤ 4 * (xa ^ 2 + xb ^ 2)) (hxa : 0 ≤ xa) (hxb : 0 ≤ xb)
    (hy : s₀ * xb ≤ py + C1 * ε₀ * nb) (hx : s₀ * xa ≤ px + C1 * ε₀ * na)
    (cy : py ^ 2 ≤ η * (Gy + Cc * (s₁ ^ 2 * nb ^ 2))) (cx : px ^ 2 ≤ η * (Gx + Cc * (s₁ ^ 2 * na ^ 2))) :
    C * (na ^ 2 + nb ^ 2) ≤ Gx + Gy := by
  have m1 : (s₀ * xb) ^ 2 ≤ 2 * py ^ 2 + 2 * C1 ^ 2 * ε₀ ^ 2 * nb ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) hy 2).trans ?_
    have := sq_nonneg (py - C1 * ε₀ * nb)
    linarith
  have m2 : (s₀ * xa) ^ 2 ≤ 2 * px ^ 2 + 2 * C1 ^ 2 * ε₀ ^ 2 * na ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) hx 2).trans ?_
    have := sq_nonneg (px - C1 * ε₀ * na)
    linarith
  set u := na ^ 2 + nb ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : s₀ ^ 2 * u ≤ 4 * ((s₀ * xa) ^ 2 + (s₀ * xb) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hX (sq_nonneg s₀); linarith
  have h2 : (s₀ * xa) ^ 2 + (s₀ * xb) ^ 2 ≤ 2 * η * (Gx + Gy) + 2 * η * Cc * s₁ ^ 2 * u + 2 * C1 ^ 2 * ε₀ ^ 2 * u := by
    rw [hu]; linarith
  have h3 : 2 * η * Cc * s₁ ^ 2 * u ≤ s₀ ^ 2 / 16 * u := mul_le_mul_of_nonneg_right (by linarith) hu0
  have h4 : 2 * C1 ^ 2 * ε₀ ^ 2 * u ≤ s₀ ^ 2 / 16 * u := by
    refine mul_le_mul_of_nonneg_right ?_ hu0
    have h5 : ε₀ ^ 2 ≤ ε₀ := by nlinarith
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * C1 ^ 2 by positivity)
    linarith
  have m3 : s₀ ^ 2 * u ≤ 16 * η * (Gx + Gy) := by linarith
  have h6 := mul_le_mul_of_nonneg_right hη2 hu0
  have h7 : 16 * η * (C * u) ≤ 16 * η * (Gx + Gy) := by linarith
  exact le_of_mul_le_mul_left h7 (by positivity)

include hs₁0 hs₁ hμ in
/-- The derivative of the subtracted part of the functional. -/
theorem pair_outside {Co Cw : ℝ} (hCo : 0 ≤ Co) (hCw : 0 ≤ Cw) {y α β gA gB wA wB x : Matrix (Fin m) (Fin r) ℝ}
    (hA : nF (gA - Pp μ y gA) ≤ Co * (s₁ * nF β)) (hB : nF (gB - Pp μ x gB) ≤ Co * (s₁ * nF α))
    (hwA : nF wA ≤ nF (gA - Pp μ y gA) + Cw * nF α) (hwB : nF wB ≤ nF (gB - Pp μ x gB) + Cw * nF β) :
    frob (α - Pp μ y α) wA + frob (β - Pp μ x β) wB ≤
      2 * (1 + projB m r ^ 2) * (Co * s₁ + Cw) * (nF α ^ 2 + nF β ^ 2) := by
  have o3 : nF (α - Pp μ y α) ≤ (1 + projB m r ^ 2) * nF α := by
    have := (nF_sub α (Pp μ y α)).trans (add_le_add le_rfl (nF_Pp μ y α)); linarith
  have o4 : nF (β - Pp μ x β) ≤ (1 + projB m r ^ 2) * nF β := by
    have := (nF_sub β (Pp μ x β)).trans (add_le_add le_rfl (nF_Pp μ x β)); linarith
  have q1 := frob_le_nF (α - Pp μ y α) wA
  have q2 := frob_le_nF (β - Pp μ x β) wB
  have a0 := nF_nonneg α
  have b0 := nF_nonneg β
  have wa0 := nF_nonneg wA
  have wb0 := nF_nonneg wB
  have hE : 0 < 1 + projB m r ^ 2 := by positivity
  generalize 1 + projB m r ^ 2 = E at *
  generalize nF α = na at *
  generalize nF β = nb at *
  set C4 := Co * s₁ + Cw with hC4
  have hC40 : 0 ≤ C4 := by positivity
  have o1 : nF wA ≤ C4 * (na + nb) := by
    have h3 : 0 ≤ Co * s₁ * na := by positivity
    have h4 : 0 ≤ Cw * nb := by positivity
    rw [hC4]; linarith
  have o2 : nF wB ≤ C4 * (na + nb) := by
    have h3 : 0 ≤ Co * s₁ * nb := by positivity
    have h4 : 0 ≤ Cw * na := by positivity
    rw [hC4]; linarith
  have h1 := q1.trans (mul_le_mul o3 o1 wa0 (by positivity))
  have h2 := q2.trans (mul_le_mul o4 o2 wb0 (by positivity))
  have h3 : E * C4 * (na + nb) ^ 2 ≤ E * C4 * (2 * (na ^ 2 + nb ^ 2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (na - nb)]) (by positivity)
  linarith

include hs₀ hs hs₁0 hs₁ hμ in
/-- The sign of the functional at the start. -/
theorem pair_start {κ : ℝ} (hκ : 0 < κ) {ε₀ : ℝ} (hε : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1)
    (hε2 : ε₀ * (4 * κ * (4 * projB m r * projK r μ * s₁) ^ 2 + 1) ≤ s₀) {a b c z : Matrix (Fin m) (Fin r) ℝ}
    (hac : nF (a - c) ≤ 2 * ε₀) (hbc : nF (b - c) ≤ 2 * ε₀) (hz : z ≠ 0) (hPz : Pp μ (c * Matrix.diagonal s) z = z) :
    0 < pairF s μ κ a b z z := by
  have hz0 : 0 < nF z := lt_of_le_of_ne (nF_nonneg _) fun h => hz (nF_eq_zero.1 h.symm)
  have hB0 := projB_pos m r
  have hK0 := projK_nonneg r hμ
  have h1 : ∀ x : Matrix (Fin m) (Fin r) ℝ, nF (x - c) ≤ 2 * ε₀ →
      nF (z - Pp μ (x * Matrix.diagonal s) z) ^ 2 ≤ (4 * projB m r * projK r μ * s₁) ^ 2 * ε₀ * nF z ^ 2 := by
    intro x hx
    have h2 : nF (z - Pp μ (x * Matrix.diagonal s) z) ≤ 2 * projB m r * projK r μ * (s₁ * (2 * ε₀)) * nF z := by
      have h3 := Pp_lipschitz hμ (c * Matrix.diagonal s) (x * Matrix.diagonal s) z
      rw [hPz] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hz0.le)
      rw [← Matrix.sub_mul]
      exact (nF_mul_diag _ hs₁).trans (mul_le_mul_of_nonneg_left ((nF_sub_comm _ _).le.trans hx) hs₁0.le)
    have k6 : ε₀ ^ 2 ≤ ε₀ := by nlinarith
    calc _ ≤ (2 * projB m r * projK r μ * (s₁ * (2 * ε₀)) * nF z) ^ 2 := pow_le_pow_left₀ (nF_nonneg _) h2 2
      _ = (4 * projB m r * projK r μ * s₁) ^ 2 * ε₀ ^ 2 * nF z ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k6 (by positivity)) (by positivity)
  have h4 := h1 b hbc
  have h5 := h1 a hac
  have h6 := le_frob_mul_diag hs z
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hκ.le
  unfold pairF
  generalize (4 * projB m r * projK r μ * s₁) ^ 2 = E at *
  have h8 : 2 * κ * E * ε₀ * nF z ^ 2 < s₀ * nF z ^ 2 := by
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    have : 4 * κ * E * ε₀ ≤ s₀ := by linarith
    linarith
  linarith

end parts

/-- The static part of Lemma 7. -/
theorem static_pair {p : ℝ≥0} (hp : 2 < p) {s : Fin r → ℝ} {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : ∀ i, s₀ ≤ s i)
    (hs₁0 : 0 < s₁) (hs₁ : ∀ i, |s i| ≤ s₁) {μ : ℝ} (hμ : 0 < μ) {R : ℝ} (hR : 0 ≤ R) {Cw : ℝ} (hCw : 0 ≤ Cw) :
    ∃ κ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), 32 * ε₀ ^ 2 ≤ (ρ / 2) ^ 2 ∧ ε₀ ≤ 1 ∧
      (∀ a b a' b' c c' : Matrix (Fin m) (Fin r) ℝ, LowState s μ R c → LowState s μ R c' → nF (a - c) ≤ ε₀ →
        nF (b - c) ≤ ε₀ → nF (a' - c') ≤ ε₀ → nF (b' - c') ≤ ε₀ → nF (a - a') ^ 2 + nF (b - b') ^ 2 ≤ ρ ^ 2 →
        0 < pairF s μ κ a b (a - a') (b - b') →
        nF (a - a') ^ 2 + nF (b - b') ^ 2 ≤ (ρ / 2) ^ 2 ∧
        ∀ (gA gB wA wB : Matrix (Fin m) (Fin r) ℝ),
          gA = sdir p (b * Matrix.diagonal s) - sdir p (b' * Matrix.diagonal s) →
          gB = sdir p (a * Matrix.diagonal s) - sdir p (a' * Matrix.diagonal s) →
          nF wA ≤ nF (gA - Pp μ (b * Matrix.diagonal s) gA) + Cw * nF (a - a') →
          nF wB ≤ nF (gB - Pp μ (a * Matrix.diagonal s) gB) + Cw * nF (b - b') →
          3 * pairF s μ κ a b (a - a') (b - b') ≤ frob gA ((b - b') * Matrix.diagonal s) +
            frob (a - a') (gB * Matrix.diagonal s) - 2 * κ * (frob ((a - a') - Pp μ (b * Matrix.diagonal s) (a - a')) wA +
              frob ((b - b') - Pp μ (a * Matrix.diagonal s) (b - b')) wB)) ∧
      ∀ a b c z : Matrix (Fin m) (Fin r) ℝ, nF (a - c) ≤ 2 * ε₀ → nF (b - c) ≤ 2 * ε₀ → z ≠ 0 →
        Pp μ (c * Matrix.diagonal s) z = z → 0 < pairF s μ κ a b z z := by
  obtain ⟨Co, hCo, hoff⟩ := offdiag_sens (m := m) (n := r) hp hμ hμ (s₁ * (R + 1))
  obtain ⟨Cc, hCc, hcoe⟩ := coercive (m := m) (n := r) hp hμ hμ (s₁ * (R + 1))
  have hB0 : 0 < projB m r := projB_pos m r
  have hK0 : 0 ≤ projK r μ := projK_nonneg r hμ
  obtain ⟨C5, hC5⟩ : ∃ C5, C5 = 2 * (1 + projB m r ^ 2) * (Co * s₁ + Cw) := ⟨_, rfl⟩
  have hC50 : 0 ≤ C5 := by rw [hC5]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = 3 * s₁ + 2 * (4 * s₁) * C5 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = s₀ ^ 2 / (32 * Cc * s₁ ^ 2 + 16 * G + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η * (32 * Cc * s₁ ^ 2) ≤ s₀ ^ 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hη2 : η * (16 * G) ≤ s₀ ^ 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ 32 * Cc * s₁ ^ 2 := by positivity
    linarith
  obtain ⟨ε, hε, hεμ, ρ₁, hρ₁, hcoe⟩ := hcoe η hη0
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = 4 * projB m r * projK r μ * s₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨C6, hC6⟩ : ∃ C6, C6 = 12 * projK r μ ^ 2 * R * s₁ ^ 2 := ⟨_, rfl⟩
  have hC60 : 0 ≤ C6 := by rw [hC6]; positivity
  obtain ⟨ρ, hρ0, hρ1, hρ2⟩ : ∃ ρ > (0 : ℝ), s₁ * ρ ≤ ρ₁ ∧ C6 * ρ ≤ 1 / 2 := by
    refine ⟨min (ρ₁ / s₁) (1 / (2 * C6 + 1)), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · have := min_le_left (ρ₁ / s₁) (1 / (2 * C6 + 1))
      rw [le_div_iff₀ hs₁0] at this; linarith
    · have := min_le_right (ρ₁ / s₁) (1 / (2 * C6 + 1))
      rw [le_div_iff₀ (by positivity)] at this
      have h0 : 0 ≤ min (ρ₁ / s₁) (1 / (2 * C6 + 1)) := le_min (by positivity) (by positivity)
      linarith
  obtain ⟨C7, hC7⟩ : ∃ C7, C7 = 4 * (4 * s₁) * (4 * projB m r * projK r μ * s₁) ^ 2 := ⟨_, rfl⟩
  have hC70 : 0 ≤ C7 := by rw [hC7]; positivity
  obtain ⟨ε₀, hε₀0, k1, k2, k3, k4, k5⟩ : ∃ ε₀ > (0 : ℝ), ε₀ ≤ 1 ∧ ε₀ * s₁ ≤ ε ∧ ε₀ * (32 * C1 ^ 2 + 1) ≤ s₀ ^ 2 ∧
      ε₀ * (16 * (6 * projB m r ^ 2 + C6 + 1)) ≤ ρ ∧ ε₀ * (C7 + 1) ≤ s₀ := by
    refine ⟨min (min 1 (ε / s₁)) (min (s₀ ^ 2 / (32 * C1 ^ 2 + 1)) (min (ρ / (16 * (6 * projB m r ^ 2 + C6 + 1)))
      (s₀ / (C7 + 1)))), lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))), (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_, ?_⟩
    · rw [← le_div_iff₀ hs₁0]; exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k7 : ε₀ ≤ ρ / 16 := by
    have : 0 ≤ ε₀ * (6 * projB m r ^ 2 + C6) := by positivity
    linarith
  refine ⟨4 * s₁, by positivity, ρ, hρ0, ε₀, hε₀0, by nlinarith, k1, ?_, fun a b c z h1 h2 hz hP =>
    pair_start hs₀ hs hs₁0 hs₁ hμ (by positivity) hε₀0.le k1 (by rw [← hC7]; exact k5) h1 h2 hz hP⟩
  intro a b a' b' c c' hc hc' hac hbc hac' hbc' hu hF
  have hX := pair_sizes hs₁0 hs₁ hF
  constructor
  · have hu0 : 0 ≤ nF (a - a') ^ 2 + nF (b - b') ^ 2 := by positivity
    have hvu := Real.sq_sqrt hu0
    have hv0 := Real.sqrt_nonneg (nF (a - a') ^ 2 + nF (b - b') ^ 2)
    have hαv : nF (a - a') ≤ √(nF (a - a') ^ 2 + nF (b - b') ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hβv : nF (b - b') ≤ √(nF (a - a') ^ 2 + nF (b - b') ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have h1 := pair_projection hs₁0 hs₁ hμ hR hc hc' hac hbc hac' hbc' hβv
    have h2 := pair_projection hs₁0 hs₁ hμ hR hc hc' hbc hac hbc' hac' hαv
    rw [← hC6] at h1 h2
    have h3 := improve_scalar hv0 (Real.sqrt_le_iff.2 ⟨hρ0.le, hu⟩) hε₀0.le k1 (sq_nonneg (projB m r)) hC60 hρ2 k4
      (nF_nonneg _) (nF_nonneg _) (by rw [hvu]; exact hX) h1 h2 rfl
    rw [← hvu]
    exact pow_le_pow_left₀ hv0 h3 2
  · intro gA gB wA wB hgA hgB hwA hwB
    have hεμ' : ε ≤ μ := by linarith
    have k2' : s₁ * ε₀ ≤ ε := by linarith
    obtain ⟨ga, ga'⟩ := hc.near_gapped hμ hs₁ hs₁0.le hac k2' hεμ'
    obtain ⟨gb, gb'⟩ := hc.near_gapped hμ hs₁ hs₁0.le hbc k2' hεμ'
    obtain ⟨ha, ha'⟩ := hc'.near_gapped hμ hs₁ hs₁0.le hac' k2' hεμ'
    obtain ⟨hb, hb'⟩ := hc'.near_gapped hμ hs₁ hs₁0.le hbc' k2' hεμ'
    have hup : ∀ {x e : Matrix (Fin m) (Fin r) ℝ}, LowState s μ R e → nF (x - e) ≤ ε₀ →
        nF (x * Matrix.diagonal s) ≤ s₁ * (R + 1) := fun {x e} he hx =>
      (nF_mul_diag x hs₁).trans (mul_le_mul_of_nonneg_left (by
        have := nF_add (x - e) e
        rw [sub_add_cancel] at this
        linarith [he.1]) hs₁0.le)
    have hαρ : nF (a - a') ≤ ρ := le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hu) hρ0.le
    have hβρ : nF (b - b') ≤ ρ := le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hu) hρ0.le
    have dy := nF_mul_diag (b - b') hs₁
    have dx := nF_mul_diag (a - a') hs₁
    have uα : (a - a') * Matrix.diagonal s = a * Matrix.diagonal s - a' * Matrix.diagonal s := Matrix.sub_mul _ _ _
    have uβ : (b - b') * Matrix.diagonal s = b * Matrix.diagonal s - b' * Matrix.diagonal s := Matrix.sub_mul _ _ _
    have cy := hcoe _ _ gb hb gb' (hup hc hbc) hb' (hup hc' hbc')
      (by rw [← uβ]; exact dy.trans ((mul_le_mul_of_nonneg_left hβρ hs₁0.le).trans hρ1))
    have cx := hcoe _ _ ga ha ga' (hup hc hac) ha' (hup hc' hac')
      (by rw [← uα]; exact dx.trans ((mul_le_mul_of_nonneg_left hαρ hs₁0.le).trans hρ1))
    have oy := hoff _ _ (gb.mono hεμ) (hb.mono hεμ) gb' (hup hc hbc) hb' (hup hc' hbc')
    have ox := hoff _ _ (ga.mono hεμ) (ha.mono hεμ) ga' (hup hc hac) ha' (hup hc' hac')
    rw [← hgA, ← uβ] at cy oy
    rw [← hgB, ← uα] at cx ox
    rw [frob_comm] at cy
    rw [← frob_mul_diag] at cx
    have sy := (le_nF_mul_diag hs₀ hs (Pp μ (a * Matrix.diagonal s) (b - b'))).trans (hc.commute hμ hs₁ hs₁0.le hac hbc (b - b'))
    have sx := (le_nF_mul_diag hs₀ hs (Pp μ (b * Matrix.diagonal s) (a - a'))).trans (hc.commute hμ hs₁ hs₁0.le hbc hac (a - a'))
    rw [← hC1] at sx sy
    have o5 := pair_outside hs₁0 hs₁ hμ hCo hCw (oy.trans (mul_le_mul_of_nonneg_left dy hCo))
      (ox.trans (mul_le_mul_of_nonneg_left dx hCo)) hwA hwB
    rw [← hC5] at o5
    have cy' := cy.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (nF_nonneg _) dy 2) hCc)) hη0.le)
    have cx' := cx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (nF_nonneg _) dx 2) hCc)) hη0.le)
    rw [mul_pow] at cy' cx'
    have m4 := growth_scalar hη0 hs₀ hη1 hη2 hε₀0.le k1 k3 hX (nF_nonneg _) (nF_nonneg _) sy sx cy' cx'
    have o7 := pair_le hs₁0 hs₁ (μ := μ) a b (a - a') (b - b')
    have o6 := mul_le_mul_of_nonneg_left o5 (show 0 ≤ 2 * (4 * s₁) by positivity)
    rw [hG] at m4
    linarith

end SchattenPDeepLinearCriticalExponents
