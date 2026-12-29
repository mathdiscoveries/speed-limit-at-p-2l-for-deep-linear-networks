/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Definitions

The objects of `Challenge.lean`: Schatten norms, products of layers, layerwise Schatten-`p` steepest
descent and its early phase, the speed limit and the hitting time, the alignment functional, and the
special families of weights used by the statements.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SchattenPDeepLinearCriticalExponents

/-! ## Matrices -/

/-- The inner product `⟨A, B⟩ = trace (Aᵀ B)` of two real matrices of the same size. -/
def frob {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ := (Aᵀ * B).trace

/-- The singular values of `A`: the square roots of the eigenvalues of `Aᵀ A` in descending order, with
multiplicity and counted from `0`, and then zeros. The nonzero ones are those with index below the rank. -/
def sval {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

/-- The Schatten-`p` norm `‖A‖_p` for `0 < p ≤ ∞`: the `ℓ^p` norm of the singular values. For `p = ∞` it
is the largest singular value, which is the operator norm; for `p = 2` it is the Frobenius norm; for
`p < 1` it is only a quasi-norm. -/
def schatten {m n : ℕ} (p : ℝ≥0∞) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if p = ∞ then sval A 0 else (∑ i : Fin n, sval A i ^ p.toReal) ^ (1 / p.toReal)

/-- `M = U diag(s) Vᵀ` is a compact singular value decomposition with `r` positive singular values in
descending order `s 0 ≥ s 1 ≥ …`: the columns of `U` are orthonormal, and so are those of `V`. In
particular `r` is the rank of `M`. -/
def IsCompactSVD {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Antitone s ∧ (∀ i, 0 < s i) ∧ M = U * Matrix.diagonal s * Vᵀ

/-! ## Networks and their training -/

/-- The weights of a linear network with `L` layers and widths `h 0, …, h L`. Layer `l` is a real matrix
with `h (l + 1)` rows and `h l` columns, given by its entries. -/
abbrev Layers {L : ℕ} (h : Fin (L + 1) → ℕ) : Type :=
  (l : Fin L) → Fin (h l.succ) → Fin (h l.castSucc) → ℝ

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The product `P(W) = W_L ⋯ W_1` of all layers, the last layer on the left. -/
def net (W : Layers h) : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ :=
  Fin.induction (motive := fun k => Matrix (Fin (h k)) (Fin (h 0)) ℝ) 1
    (fun l Q => Matrix.of (W l) * Q) (Fin.last L)

/-- The loss `F(W) = (1/2) ‖M - P(W)‖_F²`. -/
def loss (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : ℝ :=
  schatten 2 (M - net W) ^ 2 / 2

/-- `⟨R, P(W with layer l replaced by X)⟩`. It is linear in `X`, and equal to `⟨G, X⟩` for the matrix
`G = (W_L ⋯ W_{l+1})ᵀ R (W_{l-1} ⋯ W_1)ᵀ`, where layers are counted from `1`. For `R = M - P(W)` this `G`
is the negative gradient of the loss in layer `l`; for `R = M` it is the gradient of `W ↦ ⟨M, P(W)⟩`. -/
def layerPairing (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L)
    (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) : ℝ :=
  frob R (net (Function.update W l X))

/-- `X` is a steepest direction in layer `l`: it maximises `⟨G, X⟩`, with `G` as in `layerPairing`, over
the unit ball `‖X‖_p ≤ 1`. If `G = 0`, every `X` in the ball is one. -/
def IsSteepest (p : ℝ≥0∞) (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L)
    (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) : Prop :=
  schatten p (Matrix.of X) ≤ 1 ∧
    ∀ Y : Fin (h l.succ) → Fin (h l.castSucc) → ℝ, schatten p (Matrix.of Y) ≤ 1 →
      layerPairing R W l Y ≤ layerPairing R W l X

/-- `W` is absolutely continuous on every interval `[0, T]`, so it is differentiable at almost every time
`t ≥ 0` and the integral of its derivative. All curves of weights are functions on the
real line, but their values at negative times play no part. -/
def IsPath (W : ℝ → Layers h) : Prop :=
  ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval W 0 T

/-- The entrywise derivative `dW/dt` at time `t`. An entry without a derivative at `t` gets the value `0`; for
the curves of `IsPath` this happens only on a set of times of measure zero. -/
def velocity (W : ℝ → Layers h) (t : ℝ) : Layers h :=
  fun l i j => deriv (fun τ => W τ l i j) t

/-- At almost every time `t ≥ 0` every layer moves with speed at most one in the Schatten-`p` norm. -/
def HasUnitSpeed (p : ℝ≥0∞) (W : ℝ → Layers h) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l, schatten p (Matrix.of (velocity W t l)) ≤ 1

/-- `W` is a solution on `[0, ∞)` of layerwise Schatten-`p` steepest descent on the loss: it is absolutely
continuous, and at almost every time the velocity of every layer is a steepest direction for the negative
gradient. A start may have several solutions. -/
def Flow (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) : Prop :=
  IsPath W ∧ ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l,
    IsSteepest p (M - net (W t)) (W t) l (velocity W t l)

/-- `W` is a solution on `[0, ∞)` of the early flow. This is the same flow with the gradient of
`W ↦ ⟨M, P(W)⟩` in place of the negative gradient of the loss, so that `M - P(W)` is replaced by `M`. -/
def EarlyFlow (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) : Prop :=
  IsPath W ∧ ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l, IsSteepest p M (W t) l (velocity W t l)

/-! ## The speed limit -/

/-- `‖W̄_l‖_p ≤ 1` for every layer `l`. -/
def UnitStart (p : ℝ≥0∞) (Wbar : Layers h) : Prop :=
  ∀ l, schatten p (Matrix.of (Wbar l)) ≤ 1

/-- The speed limit `T_p^* = ‖M‖_{p/L} ^ (1/L)`. For `p = ∞` it is `‖M‖_∞ ^ (1/L)`. -/
def speedLimit (L : ℕ) {m n : ℕ} (p : ℝ≥0∞) (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  schatten (p / (L : ℝ≥0∞)) M ^ (1 / (L : ℝ))

/-- The hitting time `T_ε(δ; W̄)`: the infimum of the times `t ≥ 0` with `‖M - P(W(t))‖_F ≤ δ ‖M‖_F`, over
all solutions `W` of the flow with `W(0) = ε W̄`. It is `∞` if there is no such time. -/
def hittingTime (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (ε δ : ℝ)
    (Wbar : Layers h) : ℝ≥0∞ :=
  ⨅ (W : ℝ → Layers h) (_ : Flow p M W ∧ W 0 = ε • Wbar) (t : ℝ≥0)
    (_ : schatten 2 (M - net (W t)) ≤ δ * schatten 2 M), (t : ℝ≥0∞)

/-- The number `R(p, L, M)`: the lower limit as `δ → 0+` of the lower limit as `ε → 0+` of
`inf T_ε(δ; W̄) / T_p^*`, where the infimum is over the starts `W̄` with `‖W̄_l‖_p ≤ 1` for all `l`. The
speed limit is attained if this number is `1`. -/
def attainmentRatio (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) : ℝ≥0∞ :=
  liminf (fun δ : ℝ => liminf (fun ε : ℝ =>
    (⨅ (Wbar : Layers h) (_ : UnitStart p Wbar), hittingTime p M ε δ Wbar) /
      ENNReal.ofReal (speedLimit L p M)) (𝓝[>] 0)) (𝓝[>] 0)

/-- The number `R(p, L, M; W̄)` of one start `W̄`: the lower limit as `δ → 0+` of the lower limit as
`ε → 0+` of `T_ε(δ; W̄) / T_p^*`. The start stays the same in both limits, while in `attainmentRatio` it
may change with `ε` and `δ`. -/
def startRatio (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Wbar : Layers h) : ℝ≥0∞ :=
  liminf (fun δ : ℝ => liminf (fun ε : ℝ =>
    hittingTime p M ε δ Wbar / ENNReal.ofReal (speedLimit L p M)) (𝓝[>] 0)) (𝓝[>] 0)

/-! ## The straight line to the target -/

/-- The Frobenius distance at time `t` between the product `P(W(t))` and the point
`min(1, t ^ L / ‖M‖_F) M` of the straight line from `0` to `M`. -/
def lineDist (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) (t : ℝ) : ℝ :=
  schatten 2 (net (W t) - min 1 (t ^ L / schatten 2 M) • M)

/-- From the start `W̄` the product follows the straight line: `sup_{t ≥ 0}` of `lineDist` tends to `0` as
`ε → 0+`, uniformly over all solutions of the flow from `ε W̄`. -/
def FollowsLine (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Wbar : Layers h) : Prop :=
  ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h,
    Flow p M W → W 0 = ε • Wbar → ∀ t : ℝ, 0 ≤ t → lineDist M W t ≤ η

/-- From the start `W̄` the loss tends to `(1/2) max(0, ‖M‖_F - t ^ L)²` as `ε → 0+`, uniformly in `t ≥ 0`
and over all solutions of the flow from `ε W̄`. -/
def LossFollowsLine (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Wbar : Layers h) :
    Prop :=
  ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h,
    Flow p M W → W 0 = ε • Wbar → ∀ t : ℝ, 0 ≤ t →
      |loss M (W t) - max 0 (schatten 2 M - t ^ L) ^ 2 / 2| ≤ η

/-! ## Alignment -/

/-- The alignment functional `J_p(W) = ⟨M, P(W)⟩ / ∏_l ‖W_l‖_p`. It is meant for weights with all layers
nonzero; otherwise the quotient is `0` by convention. -/
def align (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : ℝ :=
  frob M (net W) / ∏ l, schatten p (Matrix.of (W l))

/-- `J_p^max = (∑ s_i ^ (p/(p-L))) ^ ((p-L)/p)` for `p > L`, the sum over the nonzero singular values
of `M`. -/
def alignMax (L : ℕ) {m n : ℕ} (p : ℝ≥0) (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (∑ i ∈ Finset.range M.rank, sval M i ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p)

/-- The set `B_p`, for `p > L`: the starts from which `J_p` tends to `J_p^max` along every solution of the
early flow. -/
def basin (p : ℝ≥0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) : Set (Layers h) :=
  {Wbar | ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
    Tendsto (fun t => align p M (W t)) atTop (𝓝 (alignMax L p M))}

/-- The bound `ρ(t) = ∏_l (t - t₀ + ‖W_l(t₀)‖_p)` for the growth of the product after the time `t₀`. -/
def growthBound (p : ℝ≥0∞) (W : ℝ → Layers h) (t₀ t : ℝ) : ℝ :=
  ∏ l, (t - t₀ + schatten p (Matrix.of (W t₀ l)))

/-- The set `K`: the weights `V` for which every layer `V_l` is a steepest direction of the early flow at
`V` itself, with nonzero gradient in every layer. For `1 < p < ∞` a gradient `G ≠ 0` has only one steepest
direction `Φ_p(G)`, and the condition is that the gradients `G_l` of `V ↦ ⟨M, P(V)⟩` are nonzero and
`V_l = Φ_p(G_l)` for every `l`. -/
def criticalSet (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) : Set (Layers h) :=
  {V | ∀ l, (∃ X, layerPairing M V l X ≠ 0) ∧ IsSteepest p M V l (V l)}

/-- The maximising part of `K`: the members of `K` at which `J_p` is largest among the members of `K`. -/
def maxCriticalSet (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) : Set (Layers h) :=
  {V | V ∈ criticalSet p M ∧ ∀ V' ∈ criticalSet p M, align p M V' ≤ align p M V}

/-- The curve `γ` approaches the set `S` as `t → ∞`: it is eventually in every open set that contains `S`.
For a compact nonempty `S` this says that the distance from `γ(t)` to `S` tends to `0`. For every nonempty
`S` it implies this. The converse can fail if `S` is not compact, but it holds for some sets that are not
compact, such as the whole space if its dimension is positive. For `S = ∅` the condition is false for every
curve. The compared theorems use it only for `K` and for the maximising part of `K`, with `L ≥ 2` and
`1 < p < ∞`. Both sets are then compact. -/
def Approaches (γ : ℝ → Layers h) (S : Set (Layers h)) : Prop :=
  ∀ O : Set (Layers h), IsOpen O → S ⊆ O → ∀ᶠ t in atTop, γ t ∈ O

/-- Stability of `S` for the direction of the early flow: for every open `O ⊇ S` there is an open `O' ⊇ S`
such that every solution with start in `O'` satisfies `W(t) / (1 + t) ∈ O` for all `t ≥ 0`. The direction
`W(t) / (1 + t)` starts at `W(0)`, and in the time `log (1 + t)` it solves an autonomous equation, because
the gradients enter the early flow only through their direction. It has the same limits as `W(t) / t`. -/
def IsStableDirection (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (S : Set (Layers h)) : Prop :=
  ∀ O : Set (Layers h), IsOpen O → S ⊆ O → ∃ O' : Set (Layers h), IsOpen O' ∧ S ⊆ O' ∧
    ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 ∈ O' → ∀ t : ℝ, 0 ≤ t → (1 + t)⁻¹ • W t ∈ O

/-- Asymptotic stability of `S` for the direction of the early flow: `S` is stable, and `W(t) / t`
approaches `S` along every solution with start in some fixed open set that contains `S`. -/
def IsAsymptoticallyStableDirection (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (S : Set (Layers h)) : Prop :=
  IsStableDirection p M S ∧ ∃ O : Set (Layers h), IsOpen O ∧ S ⊆ O ∧
    ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 ∈ O → Approaches (fun t => t⁻¹ • W t) S

/-! ## Special families of weights -/

/-- The weights `W_l = Q_l diag(w_l) Q_{l-1}ᵀ`, with one matrix `Q_k` of `k` columns for every width and
one vector `w_l` for every layer. If every `Q_k` has orthonormal columns and all `w_l` are the same vector,
the weights are balanced. -/
def diagLayers {k : ℕ} (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (w : Fin L → Fin k → ℝ) :
    Layers h :=
  fun l i j => (Q l.succ * Matrix.diagonal (w l) * (Q l.castSucc)ᵀ) i j

/-- The matrices `Q_0, …, Q_L` have orthonormal columns, `Q_0 = V` and `Q_L = U`. Weights
`diagLayers Q w` with such `Q` are aligned with `M = U diag(s) Vᵀ`. -/
def IsAlignedFrame {r : ℕ} (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) : Prop :=
  (∀ j, (Q j)ᵀ * Q j = 1) ∧ Q 0 = V ∧ Q (Fin.last L) = U

/-- The matrices `Q_0, …, Q_L` have `k` orthonormal columns, and the columns of `Q_0` and `Q_L` are matching
right and left singular vectors of `M`: `M v_i = d_i u_i` and `Mᵀ u_i = d_i v_i` for the `i`-th column `v_i`
of `Q_0` and the `i`-th column `u_i` of `Q_L`. -/
def IsSingularFrame {k : ℕ} (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : Fin k → ℝ)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) : Prop :=
  (∀ j, (Q j)ᵀ * Q j = 1) ∧ M * Q 0 = Q (Fin.last L) * Matrix.diagonal d ∧
    Mᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d

/-- `u` gives an aligned balanced solution from the start `ε w`: the curve `W_l(t) = Q_l diag(u(t)) Q_{l-1}ᵀ`,
with the same `u(t)` in all layers, solves the flow, and `u(0) = ε w`. -/
def IsAlignedSolution {r : ℕ} (p : ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (ε : ℝ) (w : Fin r → ℝ) (u : ℝ → Fin r → ℝ) :
    Prop :=
  Flow p M (fun t => diagLayers Q (fun _ => u t)) ∧ u 0 = ε • w

/-- The fraction `c_i = u_i / s_i ^ (1/L)` of mode `i`. For balanced weights with entries `u_i` the
`i`-th singular direction of the product has the coefficient `s_i c_i ^ L = u_i ^ L`. The mode is complete
when `c_i = 1`. -/
def modeFraction {r : ℕ} (L : ℕ) (s : Fin r → ℝ) (u : Fin r → ℝ) (i : Fin r) : ℝ :=
  u i / s i ^ (1 / (L : ℝ))

/-- The integrand `(x ^ (L-1) (1 - x ^ L)) ^ (-1/(p-1))` of the clock `K_p`. -/
def clockRate (L : ℕ) (p x : ℝ) : ℝ := (x ^ (L - 1) * (1 - x ^ L)) ^ (-(1 / (p - 1)))

/-- The function `K_p(c) = ∫_0^c (x ^ (L-1) (1 - x ^ L)) ^ (-1/(p-1)) dx`. It is used for `p > L ≥ 2` and
`0 ≤ c ≤ 1`, where the integral converges. -/
def modeClock (L : ℕ) (p c : ℝ) : ℝ := ∫ x in (0 : ℝ)..c, clockRate L p x

/-- The exponent `κ = (2 L - p) / (L (p - 1))`. -/
def orderExponent (L : ℕ) (p : ℝ) : ℝ := (2 * L - p) / (L * (p - 1))

/-- One vector for every width: `ξ v + η v'` for the first one, `ξ u + η u'` for the last one, and the
given vector `e k` for every width `k` between them. -/
def twoModeVector (u u' : Fin (h (Fin.last L)) → ℝ) (v v' : Fin (h 0) → ℝ)
    (e : (k : Fin (L + 1)) → Fin (h k) → ℝ) (ξ η : ℝ) : (k : Fin (L + 1)) → Fin (h k) → ℝ :=
  Function.update (Function.update e 0 (ξ • v + η • v')) (Fin.last L) (ξ • u + η • u')

/-- The weights `W_1 = e_1 (ξ v + η v')ᵀ`, `W_L = (ξ u + η u') e_{L-1}ᵀ` and `W_l = β e_l e_{l-1}ᵀ` for
`1 < l < L`, where layers are counted from `1`. Every layer has rank at most one. -/
def twoModeLayers (u u' : Fin (h (Fin.last L)) → ℝ) (v v' : Fin (h 0) → ℝ)
    (e : (k : Fin (L + 1)) → Fin (h k) → ℝ) (ξ η β : ℝ) : Layers h :=
  fun l i j => (if l.castSucc = 0 ∨ l.succ = Fin.last L then 1 else β) *
    twoModeVector u u' v v' e ξ η l.succ i * twoModeVector u u' v v' e ξ η l.castSucc j

end SchattenPDeepLinearCriticalExponents
