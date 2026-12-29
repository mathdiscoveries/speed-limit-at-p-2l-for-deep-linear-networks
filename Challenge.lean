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
# Schatten-`p` steepest descent on deep linear networks and its speed limit

A deep linear network with `L ≥ 2` layers is a product `W_L ⋯ W_1` of real matrices. It is fitted to a
target matrix `M ≠ 0` by steepest descent on `(1/2) ‖M - W_L ⋯ W_1‖_F²`, where every layer moves with
speed at most one in the Schatten-`p` norm, in continuous time. The hidden widths are at least the rank
of `M`, and the starts are `ε` times weights of norm at most one, with `ε → 0+`. For `1 < p ≤ ∞` no path
of that speed reaches `M` before the time `‖M‖_{p/L} ^ (1/L) - ε`.

* `schatten_time_optimal`, `speed_limit_attained_iff`: for `1 < p < ∞`, descent attains this limit from
  suitable starts, as `ε → 0+`, if and only if `p = 2 L` or all nonzero singular values of `M` are equal.
* `speed_limit_attained_from_fixed_start`: the same for `1 < p < ∞` with starts that do not change with `ε`.
  `trace_norm_attains_speed_limit`: for `p = 1` the limit is attained for every `M`, so `1 < p` is needed.
  `attained_at_exact_unit_speed`: along every solution, at almost every time `t ≥ 0`, each layer with nonzero
  gradient moves with speed exactly one, for `1 ≤ p ≤ ∞`. Where the limit is attained, some solutions move
  with speed exactly one in all layers at almost every time before they reach `M`.
* `certificate`, `straight_line_on_basin`, `straight_line_almost_every`: at `p = 2 L` the product follows
  the straight line `min(1, t ^ L / ‖M‖_F) M` for an open nonempty set of starts, and for almost every
  start if `L = 2` or `M` has rank one.
* `exact_rate`: the size of the deviation from that line for aligned balanced starts.
* The theorems named `early_…`, `critical_set_…`, `alignment_…` and `modes_…` describe the phase near
  zero and the order in which singular values are learned, for `1 < p < ∞`.

In the comments the nonzero singular values are `s_1 ≥ s_2 ≥ … ≥ s_r`, `r` is the rank of `M`, and layers
and modes are counted from `1`, unless a comment says otherwise. In Lean all of them are numbered from `0`:
the layer `W l` has `h (l + 1)` rows and `h l` columns, `s 0` is the largest singular value, and `s (r - 1)`
the smallest nonzero one.

The proofs in this file are placeholders.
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

/-! ## Summary and Theorem A -/

/-- **The summary statement.** Let `L ≥ 2`, `M ≠ 0`, and let all widths be at least the rank of `M`.
1. For `1 < p < ∞`, a path whose layers start with norm at most `ε` and move with speed at most one in the
   Schatten-`p` norm reaches `M` no earlier than `T_p^* - ε`.
2. For `1 < p < ∞`, steepest descent attains this limit from the best starts as `ε → 0+` if and only if
   `p = 2 L` or all nonzero singular values of `M` are equal.
3. At `p = 2 L`, if `L = 2` or `M` has rank one, the product follows the straight line to `M` from almost
   every start in the unit ball.
4. At `p = 2 L`, for every `L ≥ 2` and every rank, it does so for a nonempty open set of
   starts in the unit ball.
Parts 3 and 4 hold for every solution from such a start. -/
theorem schatten_time_optimal {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k) :
    (∀ p : ℝ≥0, 1 < p → ∀ ε : ℝ, 0 ≤ ε → ∀ W : ℝ → Layers h, IsPath W → HasUnitSpeed p W →
      (∀ l, schatten p (Matrix.of (W 0 l)) ≤ ε) →
        ∀ T : ℝ, 0 ≤ T → net (W T) = M → speedLimit L p M - ε ≤ T) ∧
    (∀ p : ℝ≥0, 1 < p → (attainmentRatio p M = 1 ↔
      p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j)) ∧
    (∀ p : ℝ≥0, p = 2 * L → (L = 2 ∨ M.rank = 1) →
      ∀ᵐ Wbar : Layers h, UnitStart p Wbar → FollowsLine p M Wbar) ∧
    (∀ p : ℝ≥0, p = 2 * L → ∃ O : Set (Layers h), IsOpen O ∧ O.Nonempty ∧
      ∀ Wbar ∈ O, UnitStart p Wbar ∧ FollowsLine p M Wbar) := by
  sorry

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
  sorry

/-- **Theorem A.** Let `L ≥ 2`, `M ≠ 0`, and let all widths be at least the rank of `M`. The number `R(p,
L, M)` is at least `1` for `1 < p ≤ ∞`. For `1 < p < ∞` it is `1` if and only if `p = 2 L` or all nonzero
singular values of `M` are equal; if neither holds, one real `c > 1` bounds the ratio from below
for all hidden widths simultaneously. For `p = ∞` it is `1`. -/
theorem speed_limit_attained_iff {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k) :
    (∀ p : ℝ≥0∞, 1 < p → 1 ≤ attainmentRatio p M) ∧
    (∀ p : ℝ≥0, 1 < p → (attainmentRatio p M = 1 ↔
      p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j)) ∧
    (∀ p : ℝ≥0, 1 < p → p ≠ 2 * L →
      (∃ i j : ℕ, sval M i ≠ 0 ∧ sval M j ≠ 0 ∧ sval M i ≠ sval M j) →
        ∃ c : ℝ, 1 < c ∧ ENNReal.ofReal c ≤ attainmentRatio p M ∧
          ∀ (g : Fin (L + 1) → ℕ) (e₀ : g 0 = h 0) (eL : g (Fin.last L) = h (Fin.last L)),
            ENNReal.ofReal c ≤ attainmentRatio (h := g) p (M.submatrix (Fin.cast eL) (Fin.cast e₀))) ∧
    attainmentRatio ∞ M = 1 := by
  sorry

/-! ## Theorem A for one start, at `p = 1`, and at exact unit speed -/

/-- **Theorem A for fixed starts.** Let `L ≥ 2`, `M ≠ 0`, and let all widths be at least the rank of
`M`. For every start `W̄` with `‖W̄_l‖_p ≤ 1` for all `l` the number `R(p, L, M; W̄)` is at least `1`, for
`1 ≤ p ≤ ∞`. For `1 < p < ∞` the infimum of `R(p, L, M; W̄)` over these starts is `1` if and only if
`p = 2 L` or all nonzero singular values of `M` are equal. If one of the two holds, one of these starts has
`R(p, L, M; W̄) = 1`. If neither holds, some real `c > 1` is a lower bound for all of them. -/
theorem speed_limit_attained_from_fixed_start {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k) :
    (∀ p : ℝ≥0∞, 1 ≤ p → ∀ Wbar : Layers h, UnitStart p Wbar → 1 ≤ startRatio p M Wbar) ∧
    (∀ p : ℝ≥0, 1 < p → ((⨅ (Wbar : Layers h) (_ : UnitStart p Wbar), startRatio p M Wbar) = 1 ↔
      p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j)) ∧
    (∀ p : ℝ≥0, 1 < p → (p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) →
      ∃ Wbar : Layers h, UnitStart p Wbar ∧ startRatio p M Wbar = 1) ∧
    (∀ p : ℝ≥0, 1 < p → p ≠ 2 * L →
      (∃ i j : ℕ, sval M i ≠ 0 ∧ sval M j ≠ 0 ∧ sval M i ≠ sval M j) →
        ∃ c : ℝ, 1 < c ∧ ∀ Wbar : Layers h, UnitStart p Wbar → ENNReal.ofReal c ≤ startRatio p M Wbar) := by
  sorry

/-- **The endpoint `p = 1`.** Let `L ≥ 2`, `M ≠ 0`, and let all widths be at least the rank of `M`. For
`p = 1` the speed limit holds as for `p > 1`: a path whose layers start with trace norm at most `ε`
and move with speed at most one in the trace norm reaches `M` no earlier than `T_1^* - ε`. But descent
attains it for every `M`: the number `R(1, L, M)` is `1`, and one start `W̄` with `‖W̄_l‖_1 ≤ 1` for all `l`
has `R(1, L, M; W̄) = 1`. So the equivalence of Theorem A, which is for `1 < p < ∞`, is false for `p = 1` if
`M` has two different nonzero singular values. -/
theorem trace_norm_attains_speed_limit {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k) :
    (∀ ε : ℝ, ∀ W : ℝ → Layers h, IsPath W → HasUnitSpeed 1 W → (∀ l, schatten 1 (Matrix.of (W 0 l)) ≤ ε) →
      ∀ T : ℝ, 0 ≤ T → net (W T) = M → speedLimit L 1 M - ε ≤ T) ∧
    attainmentRatio 1 M = 1 ∧
    ∃ Wbar : Layers h, UnitStart 1 Wbar ∧ startRatio 1 M Wbar = 1 := by
  sorry

/-- **Exact unit speed.** Let `L ≥ 2`, `M ≠ 0`, let all widths be at least the rank of `M`, and let `1 ≤ p
≤ ∞`.
1. Along every solution of the flow, at almost every time `t ≥ 0`, each layer whose gradient is not zero
   moves with speed exactly one in the Schatten-`p` norm.
2. If `p = 1`, `p = ∞`, `p = 2 L`, or all nonzero singular values of `M` are equal, there is one start `W̄`
   with `‖W̄_l‖_p ≤ 1` for all `l` such that for every small `ε > 0` some solution from `ε W̄` has the product
   `M` at the time `T_p^* - ε > 0`, and at almost every earlier time `t ≥ 0` all its layers move with speed
   exactly one. -/
theorem attained_at_exact_unit_speed {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (∀ W : ℝ → Layers h, Flow p M W → ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l,
      (∃ X, layerPairing (M - net (W t)) (W t) l X ≠ 0) → schatten p (Matrix.of (velocity W t l)) = 1) ∧
    ((p = 1 ∨ p = ∞ ∨ p = 2 * L ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) →
      ∃ Wbar : Layers h, UnitStart p Wbar ∧ ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, 0 < speedLimit L p M - ε ∧
        ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = ε • Wbar ∧ net (W (speedLimit L p M - ε)) = M ∧
          ∀ᵐ t ∂(volume.restrict (Ico 0 (speedLimit L p M - ε))), ∀ l,
            schatten p (Matrix.of (velocity W t l)) = 1) := by
  sorry

/-! ## The setting -/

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
  sorry

/-- **Solutions exist.** For `L ≥ 2` and `1 < p ≤ ∞`, the flow and the early flow have a solution on `[0,
∞)` from every start. So the statements about every solution from a start are never empty. -/
theorem solutions_exist {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0∞) (hp : 1 < p) (W₀ : Layers h) :
    (∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = W₀) ∧ ∃ W : ℝ → Layers h, EarlyFlow p M W ∧ W 0 = W₀ := by
  sorry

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
  sorry

/-- **Aligned balanced solutions.** Let `L ≥ 2`, `1 < p < ∞` and `w_i > 0`, and let `ε > 0` be so small
that `(ε w_i) ^ L < s_i` for all `i`. There is an aligned balanced solution from `ε w`, and any two agree
as long as the product has not reached `M`. Along each of them `0 < c_i ≤ 1` for the mode fractions
`c_i`, and the product is `U diag(s_i c_i ^ L) Vᵀ`. -/
theorem aligned_solution {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : 1 < p) (w : Fin r → ℝ) (hw : ∀ i, 0 < w i) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ i, (ε * w i) ^ L < s i) :
    (∃ u : ℝ → Fin r → ℝ, IsAlignedSolution p M Q ε w u) ∧
    (∀ u u' : ℝ → Fin r → ℝ, IsAlignedSolution p M Q ε w u → IsAlignedSolution p M Q ε w u' →
      ∀ T : ℝ, (∀ t ∈ Ico 0 T, net (diagLayers Q fun _ => u t) ≠ M) → ∀ t ∈ Icc 0 T, u t = u' t) ∧
    (∀ u : ℝ → Fin r → ℝ, IsAlignedSolution p M Q ε w u → ∀ t : ℝ, 0 ≤ t →
      (∀ i, 0 < modeFraction L s (u t) i ∧ modeFraction L s (u t) i ≤ 1) ∧
      net (diagLayers Q fun _ => u t) =
        U * Matrix.diagonal (fun i => s i * modeFraction L s (u t) i ^ L) * Vᵀ) := by
  sorry

/-! ## Theorem B: the exponent `p = 2 L` -/

/-- **Theorem B1, the certificate.** Let `L ≥ 2`, `p = 2 L` and `M ≠ 0`, let `W` be any solution of the
flow, and let `t₀ ≥ 0` be a time at which all layers are nonzero. Then `Ψ(t) = (⟨M, P⟩ - ‖P‖_F²/2) / ρ(t)
+ ρ(t)/2` is nondecreasing on `[t₀, ∞)`, and as long as `ρ(t) ≤ ‖M‖_F`, the product is close to `ρ(t) M /
‖M‖_F`: the squared distance is at most `2 ρ(t)² (1 - J_{2L}(W(t₀)) / ‖M‖_F)`. -/
theorem certificate {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (p : ℝ≥0) (hp : p = 2 * L)
    (W : ℝ → Layers h) (hW : Flow p M W) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hne : ∀ l, W t₀ l ≠ 0) :
    MonotoneOn (fun t => (frob M (net (W t)) - schatten 2 (net (W t)) ^ 2 / 2) / growthBound p W t₀ t +
      growthBound p W t₀ t / 2) (Ici t₀) ∧
    ∀ t : ℝ, t₀ ≤ t → growthBound p W t₀ t ≤ schatten 2 M →
      schatten 2 (net (W t) - (growthBound p W t₀ t / schatten 2 M) • M) ^ 2 ≤
        2 * growthBound p W t₀ t ^ 2 * (1 - align p M (W t₀) / schatten 2 M) := by
  sorry

/-- **Theorem B2, straight lines on the basin.** Let `L ≥ 2` and `p = 2 L`, and let all widths be at
least `r = rank M ≥ 1`. The set `B_{2L}` is open and nonempty. It contains every `W̄` with `J_{2L}(W̄) >
(‖M‖_F² - s_r²) ^ (1/2)`, where `s_r` is the smallest nonzero singular value. From every `W̄` in
`B_{2L}`, and along every choice of solutions, the product follows the straight line to `M`, and the loss
follows `(1/2) max(0, ‖M‖_F - t ^ L)²`, uniformly on `[0, ∞)`. -/
theorem straight_line_on_basin {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : p = 2 * L) :
    IsOpen (basin p M) ∧ (basin p M).Nonempty ∧
    (∀ Wbar : Layers h, √(schatten 2 M ^ 2 - s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ^ 2) < align p M Wbar →
      Wbar ∈ basin p M) ∧
    ∀ Wbar ∈ basin p M, FollowsLine p M Wbar ∧ LossFollowsLine p M Wbar := by
  sorry

/-- **Theorem B3, almost every start.** Let `L ≥ 2` and `p = 2 L`, and let all widths be at least `rank M
≥ 1`. If `M` has rank one, or if `L = 2`, then almost every `W̄` lies in `B_{2L}`. So from almost every
`W̄`, and along every choice of solutions, the product and the loss follow the straight line. -/
theorem straight_line_almost_every {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k)
    (hcase : M.rank = 1 ∨ L = 2) (p : ℝ≥0) (hp : p = 2 * L) :
    (∀ᵐ Wbar : Layers h, Wbar ∈ basin p M) ∧
    ∀ᵐ Wbar : Layers h, FollowsLine p M Wbar ∧ LossFollowsLine p M Wbar := by
  sorry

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
  sorry

/-- **Theorem B4, uniqueness before the first completion.** Let `L ≥ 2`, `p = 2 L`, `w_i > 0`, and let `ε
> 0` be so small that `(ε w_i) ^ L < s_i` for all `i`. Then every solution of the flow from the aligned
balanced start `ε W̄` coincides with the aligned balanced solution up to the first time at which some
mode completes. -/
theorem unique_before_completion {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : p = 2 * L) (w : Fin r → ℝ) (hw : ∀ i, 0 < w i) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ i, (ε * w i) ^ L < s i) :
    ∀ (u : ℝ → Fin r → ℝ) (W : ℝ → Layers h), IsAlignedSolution p M Q ε w u → Flow p M W →
      W 0 = ε • diagLayers Q (fun _ => w) →
        ∀ T : ℝ, (∀ t ∈ Ico 0 T, ∀ i, modeFraction L s (u t) i < 1) →
          ∀ t ∈ Icc 0 T, W t = diagLayers Q (fun _ => u t) := by
  sorry

/-! ## Theorem C: the early phase and the order of the modes -/

/-- **Theorem C1, positive alignment.** Let `L ≥ 2`, `1 < p < ∞`, `M ≠ 0`, and let all widths be at least
the rank of `M`. For almost every start, every solution of the early flow satisfies `⟨M, P⟩ > 0` from
some finite time on. -/
theorem early_alignment_positive {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0) (hw : ∀ k, M.rank ≤ h k)
    (p : ℝ≥0) (hp : 1 < p) :
    ∀ᵐ Wbar : Layers h, ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → 0 < frob M (net (W t)) := by
  sorry

/-- **Theorem C1, negative alignment ends.** Let `L ≥ 2` and `1 < p < ∞`. There is a constant `C` that
depends only on `r`, `p` and `L` such that for all widths and every target of rank `r ≥ 1`, every
solution of the early flow with `⟨M, P(W(0))⟩ < 0` reaches `⟨M, P⟩ = 0` within the time `C (|⟨M,
P(W(0))⟩| / s_r) ^ (1/L)`, where `s_r` is the smallest nonzero singular value of the target. -/
theorem early_negative_alignment_ends {L : ℕ} (hL : 2 ≤ L) {r : ℕ} (hr : 0 < r) (p : ℝ≥0) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ) (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ),
      IsCompactSVD M U s V → ∀ W : ℝ → Layers h, EarlyFlow p M W → frob M (net (W 0)) < 0 →
        ∃ t : ℝ, 0 ≤ t ∧
          t ≤ C * (|frob M (net (W 0))| / s ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) ^ (1 / (L : ℝ)) ∧
          frob M (net (W t)) = 0 := by
  sorry

/-- **Theorem C1, monotone alignment and limits.** Let `L ≥ 2` and `1 < p < ∞`. The set `K` is compact.
Along every solution of the early flow with `⟨M, P(W(t₁))⟩ > 0` at a time `t₁ ≥ 0`, this quantity stays
positive and `J_p` is nondecreasing from `t₁` on, and `W(t) / t` approaches `K`. -/
theorem early_alignment_monotone {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : ℝ≥0) (hp : 1 < p) :
    IsCompact (criticalSet (h := h) p M) ∧
    ∀ W : ℝ → Layers h, EarlyFlow p M W → ∀ t₁ : ℝ, 0 ≤ t₁ → 0 < frob M (net (W t₁)) →
      (∀ t : ℝ, t₁ ≤ t → 0 < frob M (net (W t))) ∧
      MonotoneOn (fun t => align p M (W t)) (Ici t₁) ∧
      Approaches (fun t => t⁻¹ • W t) (criticalSet p M) := by
  sorry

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
  sorry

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
  sorry

/-- **Theorem C2, the largest alignment.** Let `L ≥ 2`, `1 < p < ∞`, and let all widths be at least `rank
M ≥ 1`. Over all weights with nonzero layers, the largest value of `J_p` is `s_1`, the largest singular
value of `M`, if `p ≤ L`, and `J_p^max` if `p > L`. The largest value is attained, also by members of
`K`, so the maximising part of `K` consists of the members of `K` with this value. -/
theorem alignment_maximum {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : 1 < p) :
    (p ≤ L → IsGreatest {a | ∃ W : Layers h, (∀ l, W l ≠ 0) ∧ align p M W = a} (s ⟨0, hr⟩) ∧
      (maxCriticalSet p M).Nonempty ∧
      maxCriticalSet p M = {W : Layers h | W ∈ criticalSet p M ∧ align p M W = s ⟨0, hr⟩}) ∧
    (L < p → IsGreatest {a | ∃ W : Layers h, (∀ l, W l ≠ 0) ∧ align p M W = a} (alignMax L p M) ∧
      alignMax L p M = (∑ i, s i ^ ((p : ℝ) / (p - L))) ^ (((p : ℝ) - L) / p) ∧
      (maxCriticalSet p M).Nonempty ∧
      maxCriticalSet p M = {W : Layers h | W ∈ criticalSet p M ∧ align p M W = alignMax L p M}) := by
  sorry

/-- **Theorem C2, stability.** Let `L ≥ 2`, `1 < p < ∞`, and let all widths be at least `rank M ≥ 1`. The
maximising part of `K` is asymptotically stable for the direction of the early flow. Every other member
`V` of `K` has, in each of its neighbourhoods, weights with nonzero layers and strictly larger `J_p`, and
no solution of the early flow from weights with larger `J_p` converges in direction to `V`. -/
theorem critical_set_stability {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : 1 < p) :
    IsAsymptoticallyStableDirection (h := h) p M (maxCriticalSet p M) ∧
    ∀ V₀ ∈ criticalSet (h := h) p M, V₀ ∉ maxCriticalSet p M →
      (∀ O ∈ 𝓝 V₀, ∃ V₁ ∈ O, (∀ l, V₁ l ≠ 0) ∧ align p M V₀ < align p M V₁) ∧
      ∀ W : ℝ → Layers h, EarlyFlow p M W → align p M V₀ < align p M (W 0) →
        ¬ Tendsto (fun t => t⁻¹ • W t) atTop (𝓝 V₀) := by
  sorry

/-- **Theorem C2, the maximisers.** Let `L ≥ 2`, `1 < p < ∞`, and let all widths be at least `r = rank M
≥ 1`. For `p > L` every member of the maximising part of `K` has a product of rank `r`, equal up to a
positive factor to `U diag(s_i ^ (L/(p-L))) Vᵀ`, and along every solution of the early flow whose
direction approaches the maximising part (equivalently, whose alignment tends to its maximum),
`P / ‖P‖_F` tends to `U diag(s_i ^ (L/(p-L))) Vᵀ` divided by
its Frobenius norm. For `p < L`, and for `p = L` if the largest singular value is simple, the product of
every member of the maximising part has rank one. The layers have a common chain of one-column
frames with coefficient one, the alignment is `s_1`, and the product is `u vᵀ` for unit vectors with
`M v = s_1 u` and
`Mᵀ u = s_1 v`. -/
theorem maximiser_products {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : 1 < p) :
    (L < p → ∀ N : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ,
      N = U * Matrix.diagonal (fun i => s i ^ ((L : ℝ) / (p - L))) * Vᵀ →
        (∀ W ∈ maxCriticalSet (h := h) p M, (net W).rank = r ∧
          (schatten 2 (net W))⁻¹ • net W = (schatten 2 N)⁻¹ • N) ∧
        ∀ W : ℝ → Layers h, EarlyFlow p M W →
          (Approaches (fun t => t⁻¹ • W t) (maxCriticalSet p M) ↔
            Tendsto (fun t => align p M (W t)) atTop (𝓝 (alignMax L p M))) ∧
          (Approaches (fun t => t⁻¹ • W t) (maxCriticalSet p M) →
            Tendsto (fun t => (schatten 2 (net (W t)))⁻¹ • net (W t)) atTop (𝓝 ((schatten 2 N)⁻¹ • N)))) ∧
    ((p < L ∨ (p = L ∧ ∀ i : Fin r, i ≠ ⟨0, hr⟩ → s i < s ⟨0, hr⟩)) →
      ∀ W ∈ maxCriticalSet (h := h) p M, (net W).rank = 1 ∧ align p M W = s ⟨0, hr⟩ ∧
        (∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin 1) ℝ,
          (∀ j, (Q j)ᵀ * Q j = 1) ∧ W = diagLayers Q (fun _ _ => 1)) ∧
        ∃ (u : Fin (h (Fin.last L)) → ℝ) (v : Fin (h 0) → ℝ), u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧
          M *ᵥ v = s ⟨0, hr⟩ • u ∧ Mᵀ *ᵥ u = s ⟨0, hr⟩ • v ∧ net W = Matrix.vecMulVec u v) := by
  sorry

/-- **Theorem C3, almost every start.** Let `p > L ≥ 2`, let all widths be at least `r = rank M ≥ 1`, and
let `M` have rank one or let `L = 2`. For almost every start, along every solution of the early flow,
`W(t) / t` approaches the maximising part of `K`, and `P / ‖P‖_F` tends to `N / ‖N‖_F`, where `N = U
diag(s_i ^ (L/(p-L))) Vᵀ` has rank `r`. -/
theorem early_full_rank_almost_every {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V) (hw : ∀ k, r ≤ h k)
    (p : ℝ≥0) (hp : L < p) (hcase : r = 1 ∨ L = 2) (N : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (hN : N = U * Matrix.diagonal (fun i => s i ^ ((L : ℝ) / (p - L))) * Vᵀ) :
    N.rank = r ∧ ∀ᵐ Wbar : Layers h, ∀ W : ℝ → Layers h, EarlyFlow p M W → W 0 = Wbar →
      Approaches (fun t => t⁻¹ • W t) (maxCriticalSet p M) ∧
      Tendsto (fun t => (schatten 2 (net (W t)))⁻¹ • net (W t)) atTop (𝓝 ((schatten 2 N)⁻¹ • N)) := by
  sorry

/-- **Theorem C4(i), the clock and the order of the modes for `p > L`.** Let `L ≥ 2`. The statement is
about aligned balanced solutions from `ε w`, `w_i > 0`, as `ε → 0+`. The number `K_p(1)` is finite. There
is a strictly increasing clock `S` with `S(0) = 0`, which depends on the solution, such that `K_p(c_i(t))
- s_i ^ κ S(t)` tends to `0`, uniformly in `t` until mode `i` completes. The time at which mode `i`
completes tends to a finite limit `τ_i > 0`. Modes with equal singular values have the same `τ_i`. For
distinct singular values, the larger one has the smaller `τ_i` if `L < p < 2 L`, and the larger `τ_i` if
`p > 2 L`. All `τ_i` are equal if `p = 2 L`. -/
theorem modes_complete_in_order {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : L < p) (w : Fin r → ℝ) (hw : ∀ i, 0 < w i) :
    IntervalIntegrable (clockRate L p) volume 0 1 ∧
    (∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ u : ℝ → Fin r → ℝ,
      IsAlignedSolution p M Q ε w u → ∃ S : ℝ → ℝ, S 0 = 0 ∧ StrictMonoOn S (Ici 0) ∧
        ∀ (i : Fin r) (t : ℝ), 0 ≤ t → (∀ t' ∈ Ico 0 t, modeFraction L s (u t') i < 1) →
          |modeClock L p (modeFraction L s (u t) i) - s i ^ orderExponent L p * S t| ≤ η) ∧
    ∃ τ : Fin r → ℝ, (∀ i, 0 < τ i) ∧
      (∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ u : ℝ → Fin r → ℝ,
        IsAlignedSolution p M Q ε w u → ∀ i, ∃ T : ℝ, 0 ≤ T ∧ |T - τ i| ≤ η ∧
          modeFraction L s (u T) i = 1 ∧ ∀ t ∈ Ico 0 T, modeFraction L s (u t) i < 1) ∧
      (∀ i j, s i = s j → τ i = τ j) ∧
      (p < 2 * L → ∀ i j, s j < s i → τ i < τ j) ∧
      (p = 2 * L → ∀ i j, τ i = τ j) ∧
      (2 * L < p → ∀ i j, s j < s i → τ j < τ i) := by
  sorry

/-- **Theorem C4(ii), one mode at a time for `p ≤ L`.** Let `L ≥ 2`. The statement is about aligned
balanced solutions from `ε w`, `w_i > 0`. Let `1 < p < L`, and let `j` be the only index at which `s_i ^
(-1/(p-1)) w_i ^ (-(L-p)/(p-1))` is smallest; or let `p = L` and let `j` be the only index at which `s_i`
is largest. Then for every `θ` in `(0, 1)` and all small `ε > 0`, the fraction `c_j` takes the value `θ`, and
whenever it does, all other fractions are arbitrarily small. -/
theorem modes_one_at_a_time {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : 1 < p) (w : Fin r → ℝ) (hw : ∀ i, 0 < w i) (j : Fin r)
    (hj : (p < L ∧ ∀ i, i ≠ j →
        s j ^ (-(1 / ((p : ℝ) - 1))) * w j ^ (-((L - (p : ℝ)) / (p - 1))) <
          s i ^ (-(1 / ((p : ℝ) - 1))) * w i ^ (-((L - (p : ℝ)) / (p - 1)))) ∨
      (p = L ∧ ∀ i, i ≠ j → s i < s j)) :
    ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ u : ℝ → Fin r → ℝ,
      IsAlignedSolution p M Q ε w u →
        (∃ t : ℝ, 0 ≤ t ∧ modeFraction L s (u t) j = θ) ∧
        ∀ t : ℝ, 0 ≤ t → modeFraction L s (u t) j = θ → ∀ i, i ≠ j →
          |modeFraction L s (u t) i| ≤ η := by
  sorry

/-- **Theorem C4(iii), every mode can win for `p < L`.** Let `L ≥ 2`, `1 < p < L` and let `j` be any
mode. There is a nonempty open set of diagonal starts `Q_l diag(w_l) Q_{l-1}ᵀ`, with layer norms strictly
below one and vectors `w_l` that may differ from layer to layer, from each of which some solution of the early flow stays diagonal, and
along every solution from it that stays diagonal, `W(t) / t` converges to the rank-one direction `q_{l,j}
q_{l-1,j}ᵀ` of mode `j`. In the space of all weights this direction is not stable if `s_j < s_1`. -/
theorem modes_diagonal_starts {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : ℝ≥0) (hp : 1 < p) (hpL : p < L) (j : Fin r) :
    (∃ D : Set (Fin L → Fin r → ℝ), IsOpen D ∧ D.Nonempty ∧ ∀ w ∈ D,
      (∀ l, schatten p (Matrix.of (diagLayers Q w l)) < 1) ∧
      (∃ v : ℝ → Fin L → Fin r → ℝ, EarlyFlow p M (fun t => diagLayers Q (v t)) ∧ v 0 = w) ∧
      ∀ v : ℝ → Fin L → Fin r → ℝ, EarlyFlow p M (fun t => diagLayers Q (v t)) → v 0 = w →
        Tendsto (fun t => t⁻¹ • diagLayers Q (v t)) atTop
          (𝓝 (diagLayers Q fun _ => Pi.single j 1))) ∧
    (s j < s ⟨0, hr⟩ → ¬ IsStableDirection p M {diagLayers Q fun _ => Pi.single j 1}) := by
  sorry

/-- **Theorem C4(iv), a family of rank one.** Let `L ≥ 2`, `1 < p < ∞` and `s_1 > s_2`, and let `e_1, …,
e_{L-1}` be unit vectors. From every start `W_1 = e_1 (ξ v_2 + η v_1)ᵀ`, `W_L = (ξ u_2 + η u_1)
e_{L-1}ᵀ`, `W_l = β e_l e_{l-1}ᵀ` for `1 < l < L`, with `ξ, η, β > 0`, some solution of the early flow
keeps this form with positive `ξ, η, β`. On it `η = C ξ ^ (s_1/s_2)` with a constant `C > 0`, so the
tangent `η/ξ` of the angle to mode 2 is `C ξ ^ (s_1/s_2 - 1)`. As long as this tangent is at most `κ`, it
lies between `C (ξ(0) + t / (1 + (κ s_1/s_2)²) ^ (1/2)) ^ (s_1/s_2 - 1)` and `C (ξ(0) + t) ^ (s_1/s_2 -
1)`. The product has rank one on this solution. If `p > L`, `r ≥ 3` and all widths are at least `r`,
another solution from the same start has a product of rank two for all `t > 0`. -/
theorem modes_rank_one_family {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 1 < r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hM : IsCompactSVD M U s V)
    (hs : s ⟨1, hr⟩ < s ⟨0, Nat.zero_lt_of_lt hr⟩) (p : ℝ≥0) (hp : 1 < p)
    (e : (k : Fin (L + 1)) → Fin (h k) → ℝ) (he : ∀ k, k ≠ 0 → k ≠ Fin.last L → e k ⬝ᵥ e k = 1)
    (ξ₀ η₀ β₀ : ℝ) (hξ : 0 < ξ₀) (hη : 0 < η₀) (hβ : 0 < β₀)
    (form : ℝ → ℝ → ℝ → Layers h)
    (hform : form = twoModeLayers (fun i => U i ⟨1, hr⟩) (fun i => U i ⟨0, Nat.zero_lt_of_lt hr⟩)
      (fun i => V i ⟨1, hr⟩) (fun i => V i ⟨0, Nat.zero_lt_of_lt hr⟩) e)
    (a : ℝ) (ha : a = s ⟨0, Nat.zero_lt_of_lt hr⟩ / s ⟨1, hr⟩) :
    (∃ (ξ η β : ℝ → ℝ) (C : ℝ), ξ 0 = ξ₀ ∧ η 0 = η₀ ∧ β 0 = β₀ ∧ 0 < C ∧
      EarlyFlow p M (fun t => form (ξ t) (η t) (β t)) ∧
      ∀ t : ℝ, 0 ≤ t → 0 < ξ t ∧ 0 < η t ∧ 0 < β t ∧ η t = C * ξ t ^ a ∧
        η t / ξ t = C * ξ t ^ (a - 1) ∧
        (∀ κ : ℝ, η t / ξ t ≤ κ →
          C * (ξ₀ + t / √(1 + (κ * a) ^ 2)) ^ (a - 1) ≤ η t / ξ t ∧
          η t / ξ t ≤ C * (ξ₀ + t) ^ (a - 1)) ∧
        (net (form (ξ t) (η t) (β t))).rank = 1) ∧
    (L < p → 3 ≤ r → (∀ k, r ≤ h k) → ∃ W : ℝ → Layers h, EarlyFlow p M W ∧ W 0 = form ξ₀ η₀ β₀ ∧
      ∀ t : ℝ, 0 < t → (net (W t)).rank = 2) := by
  sorry

end SchattenPDeepLinearCriticalExponents
