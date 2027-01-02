# How the Lean proof follows `proof.md`

All 28 theorems of `Challenge.lean` are proved in the library `SchattenPDeepLinearCriticalExponents`, without a cited result as a hypothesis. This file goes through `proof.md` from start to end and names the Lean theorem for each lemma and each separate argument. All names are in the namespace `SchattenPDeepLinearCriticalExponents`, and the module with the proof is given in brackets.

- **proved** means that the Lean theorem states the step, or a more general form of it.
- **replaced** means that the Lean proof reaches the same conclusion by another argument, or needs less than the written step. The text says what Lean proves.

## Notation

- `net W` is `P(W)`, `lay W l` is the layer `W_l` as a matrix, `nF` is the Frobenius norm, `frob` the inner product, and `sval A i` the singular values in descending order, counted from `0`.
- `grad R W l` is `(W_L...W_{l+1})^T R (W_{l-1}...W_1)^T`. So `G_l` is `grad (M - P) W l` and `G_l^0` is `grad M W l`.
- `res M c W` is `M - c P(W)`, and `pot M c W` is `<M,P> - (c/2)||P||_F^2`.
- `GFlow p M c W` is the steepest descent flow with the residual `M - c P`. For `c = 1` it is `Flow` (`flow_iff_gflow`), for `c = 0` it is `EarlyFlow` (`earlyFlow_iff_gflow`) [Energy]. Many lemmas are proved once for all real `c`.
- `dnorm p` is the dual norm `||.||_q`, and `rate p M c W` is `sum_l ||grad (M - c P) W l||_q`.
- `sdir p G` is `Phi_p(G)`. `sfun f A` is `U diag(f(sigma_i)) V^T` for a compact singular value decomposition `A = U diag(sigma_i) V^T` with the nonzero singular values `sigma_i` of `A`. The coefficients `f(sigma_i)` need not be positive.
- `jmax L p M` is the largest alignment of Theorem C2: `J_p^max` for `p > L`, and the largest singular value of `M` for `p <= L`.
- `IsFrac L p s c` says that the curves `c_i`, with values in `(0,1]`, solve the scalar system (7.2).

## Introduction of `proof.md`

| Step | Status | Lean |
|---|---|---|
| `Phi_p(G)` is the only maximiser of `<G,X>` over the unit ball for `G != 0`, `1<p<infty`, with the value of the dual norm | proved | `sdir_spec` (value, for `1<p<=infty`), `eq_sdir` (uniqueness, for finite `p`) [Duality]; `steepest_direction_unique` [SpeedLimit] |
| `Phi_p` is 0-homogeneous and continuous off `0` | proved | `sdir_smul` for positive factors [MatrixCurves], `continuousOn_sdir` [Sweep], both for `1<p<infty` |
| The derivatives of `F` and of `<M,P>` along solutions | proved | `GFlow.ae_hasDerivAt_pot`, and in integrated form `GFlow.pot_sub` [Energy]. For `c = 1` the potential is `‖M‖_F^2/2 - F` |
| `<G_l,W_l> = <M-P,P>` and `<G_l^0,W_l> = <M,P>` | proved | `frob_grad_lay`, for every residual [Chain] |
| Solutions exist globally | replaced | `exists_gflow` [Scheme], `solutions_exist` [SpeedLimit]. For `1<p<=infty` the solutions constructed here are limits of Euler steps |
| Uniform limits of solutions are solutions, also when the right sides converge | replaced | `exists_limit_gflow` [Limits]. For `1<p<=infty` the proof uses the energy form of the flow: a curve of layer speeds at most one is a solution if and only if the potential grows by at least the integral of `rate` (`GFlow.energy`, `Energy.gflow` [Energy]). This property passes to limits (`energy_of_limit` [Limits]). The theorem also contains the selection of a convergent subsequence. The target `M` is fixed, and the residuals are `M - c_n P` with real numbers `c_n -> c` |

Lean does not prove that `Phi_p` is the gradient of the dual norm, that it is analytic along matrices of constant rank, or that local Lipschitz continuity can fail at nonzero rank drops for `p>2`. The Lean proofs do not need this. They use the maximiser property, the continuity, and bounds for differences of steepest directions (`sdir_sens` [Sensitivity], `sdir_local` [SdirLocal], `offdiag_sens` [GapEstimates]).

## Section 0

| Step | Status | Lean |
|---|---|---|
| Lemma 0 | proved | `sum_rpow_le_of_prod_le` [Products], in the form with products: nonnegative `x_i`, `y_i` with `x` nonincreasing take the place of `e^{x_i}`, `e^{y_i}`. It contains the case of equality |
| Horn's inequality | proved | `horn` for two matrices [Horn], `horn_net` for all layers [Products]. The proof uses Gram determinants (`det_gram`, `det_gram_mul_le`, `sval_mul_orth_le` [Horn]) |
| Hoelder's inequality for `L` factors | proved | `sum_prod_rpow_le` [Products] |
| (0.1) | proved | `schatten_net_le` [Products], for every exponent `0<p<=infty` |
| The case of equality in (0.1) | replaced | It is used only in Section 1, where `critical_diag` [CriticalSet] gives the singular values of the layers. Lean does not prove the general statement on proportional singular values. See below |
| Easy half: the growth of each layer, the bound for the product and the time limit, for `1<=p<=infty` | proved | `schatten_le_of_unitSpeed`, `net_le_of_unitSpeed`, `speedLimit_le_of_hit` [TraceSpeed], for locally absolutely continuous paths with layer speeds at most one at almost every time. Instead of the integral of the norm of `W_l'`, the Lean proof for `p>1` bounds the growth of `<G,W_l>` by `||G||_q` times the elapsed time, for every fixed matrix `G` (`speed_of_hasUnitSpeed` [Energy], with `schatten_le_iff` [Duality]), and it obtains `p=1` as a limit from `p>1` (`speed_one_of_hasUnitSpeed` [TraceSpeed]). `speed_limit` [SpeedLimit] states the bounds for `1<p<=infty` |
| Easy half: the loss bound at `p=2L` | proved | `speed_limit` [SpeedLimit] |

## Section 1, Theorem A

The conclusion is `speed_limit_attained_iff` [TheoremA].

| Step | Status | Lean |
|---|---|---|
| `R >= 1` for `1<p<=infty` | proved | `one_le_ratio` [TheoremA], for `p = infty` too |
| The explicit bound for `p = infty` and a fixed `delta` | replaced | `one_le_ratio` [TheoremA] uses the continuity of the quasi-norm for all `1<p<=infty`. The explicit bound is not proved separately |
| Near attainment, also for varying widths, and the compression and uniform convexity estimates of Section 1 | replaced | `gap_wide` [TheoremA] takes a sequence of near hits with no common gap above one. Put `T=T_p^*`. On `[T/3,2T/3]`, `Compression.select` [Compression] selects a time using the integral of the rate minus the derivative of the potential along the reference product `(t/T)^L M`. At each hidden interface `Compression.exists_map` retains the prefix images at both endpoints, the selected time and the hit, and the transposed suffix image at the selected time. This uses only `4h_0+h_L` coordinates. By `Compression.norms`, `pre_compress`, `suf_compress`, `grad_compress` and `candidate` in the same namespace, the projected path still obeys the speed bound, agrees in product at these four times and has no larger rate at the selected time. `exists_limit` [Limits] gives a subsequence in fixed dimensions with a speed-bounded limit from zero reaching `M` at `T`. No Clarkson inequality is needed |
| Straight lines | replaced | `straight_of_tight` [TheoremA]: for `1<p<infty` and `T > 0`, a curve from `0` of unit speed whose norm at time `T` is `T` equals `t V` on `(0,T]` for a fixed `V`. The proof does not use the strict convexity of `S_p`. A matrix `G` of dual norm at most one with `<G,X> = ‖X‖_p` (`exists_norming` [Duality]) shows that `Y(t)/t` maximises `<G,.>`, and the maximiser is unique (`eq_sdir`) |
| `V_l = Phi_p(Gamma_l)` | replaced | `Compression.recover` [Compression] and `gap_wide` [TheoremA]. The limiting ray has the reference potential at both interval endpoints. Passing to a subsequence of the selected times shows that at one interior time its velocity attains the steepest rate. Positive rescaling then puts `V` in `K`. The projected paths need not solve the flow |
| Horn's inequality and Lemma 0 for `gamma_i`, and the equation for `s_i` | replaced | `critical_diag` [CriticalSet] writes `V_l = Q_l diag(sigma) Q_{l-1}^T` with singular vectors of `M` for the values `f sigma_i^{p-L}`, where `f = <M,P(V)>`. From `T^L P(V) = M` these values are also `T^L sigma_i^L`. So `sigma_i^{p-2L}` is the same for all `i`, and `p != 2L` gives equal singular values |
| A constant `c > 1` independent of hidden widths | proved | `uniform_gap` [TheoremA] applies `gap_wide` in auxiliary dimensions determined by the endpoint sizes. `exists_gt_one` specialises the result to one choice of widths |
| Converse | proved | `ratio_le_one_of` [TheoremA] with the solution of `ray_flow` [DiagPath], which moves along a ray through a member of `K`, and `ratio_le` [TheoremA] |
| `p = infty` | proved | `top_flow` [DiagPath], `ratio_top_le_one` [TheoremA] |
| `p = 1`: the value `T_1^* = sum_i s_i^{1/L}`, the bound for the product and the time limit | proved | `speedLimit_one` [TraceHit], `net_le_of_unitSpeed` and `speedLimit_le_of_hit` [TraceSpeed] |
| `p = 1`: the start `Wbar_l = q_{l,1} q_{l-1,1}^T`, the path (1.3), the inclusion between the switches and the stopping time | replaced | `trace_solution` [TraceHit]: for `L>=2`, `M != 0` and widths at least `r` there are one start with layers of trace norm at most one and a number `eps_0>0` such that for `0<eps<eps_0` some solution for `p=1` from `eps*Wbar` has the product `M` at the time `T_1^*-eps>0`. The start is aligned and balanced, and the solution is the limit of a subsequence of aligned balanced solutions for exponents that decrease to `1` (see "The supplement to Theorem A" below). Lean does not prove that (1.3) solves the flow, and has no explicit value of `eps_0`. The claims need only small `eps` |
| `p = 1`: speed one before the stopping time | replaced | `exact_speed_of_hit` [FixedStart], at almost every time before `T_1^*-eps`, for every locally absolutely continuous path of layer speeds at most one at almost every time that starts with layer norms at most `eps` and has the product `M` at that time, if `T_1^*-eps >= 0` |
| `p = 1`: `R(1,L,M) = 1` and `R(1,L,M;Wbar) = 1` for one start | proved | `one_le_ratio_of_one_le`, `ratio_le_startRatio`, `startRatio_le`, `trace_norm_attains_speed_limit` [FixedStart] |

The example with the Cantor function in the easy half of Section 0 shows why the path has to be locally absolutely continuous. It is not a step of the proof and is not formalized.

The remarks on failure of the finite-exponent argument at infinity and the illustrative examples, such as the one with `M=diag(2,1)` at `p=1`, are not used.

## Section 2, Theorem B1

| Step | Status | Lean |
|---|---|---|
| The lower bound for `‖G_l‖_q`, and `rho'/rho` | proved | `le_dnorm_grad`, `hasDerivAt_growthBound` [Certificate] |
| `‖P‖_F <= rho` | proved | `Speed.net_le_growthBound` [Certificate] |
| `Psi` is nondecreasing, and the bound for the distance | proved | `certificate` [Certificate] |
| (2.1), after arrival | proved | `certificate_all` [Basin]. If `rho(t_0) <= ‖M‖_F`, it bounds the distance to `min(1, rho(t)/‖M‖_F) M` for all `t >= t_0` |

## Section 3, the early flow

| Step | Status | Lean |
|---|---|---|
| Lemma 1 | replaced | `gradient_inequality` [GradientIneq]: `s_r abs(f)^{L-1} <= r^{L-1} prod_l sigma_1(G_l^0)`. It has the largest singular values instead of the Frobenius norms, and the constant `r^{L-1}` instead of `r^{L-2}`. The words are multiplied in `gradProd_eq` and bounded in `sval_gradProd_le`. Instead of the sum of the powers of all eigenvalues, `abs_trace_pow_le` uses one complex eigenvalue of largest modulus to bound the power of a trace |
| Lemma 2 | proved | `rate_zero_ge`, `amgm`, `early_negative_alignment_ends` [EarlyNegative] |
| Lemma 3, (3.1) | replaced | `GFlow.ratio_le` [EarlyMonotone], an integrated form: for `0 <= a <= b` and `f(W(a)) > 0`, `J_p(W(a)) prod_l (b-a+‖W_l(a)‖_p) <= f(W(b))`. It gives `GFlow.frob_pos` and `GFlow.align_le` |
| Lemma 3, limits of the direction | replaced | The proof rescales the time instead of using limit sets in logarithmic time. For `tau_n -> infty`, a subsequence of the rescaled curves `u -> W(tau_n u)/tau_n` converges, uniformly on every `[0,T]`, to a solution of the early flow from `0` with constant positive `J_p` at the times `u > 0` (inside the proof of `GFlow.direction_limit`), and such a curve takes a value in `K` at time `1` (`critical_of_const`). The limit of `J_p` exists by `GFlow.exists_align_limit`, and `GFlow.approaches` gives the approach to the members of `K` with this value [EarlyMonotone] |
| `K` is compact | proved | `isCompact_criticalSet`, `early_alignment_monotone` [EarlyMonotone] |
| Lemma 4, `G_l^0 = f U_l Sigma_l^{p-1} R_l^T` | proved | `critical_grad` [CriticalSet] |
| Lemma 4, the identity between neighbouring layers and the choice of bases | proved | `mid_succ`, `mid_castSucc`, `exists_next_frame`, `critical_step`, `critical_diag` [CriticalSet] |
| Lemma 4, the values of `Sigma` and `J_p`, and the converse | proved | `critical_weights`, `frame_index`, `diag_critical`, `critical_set_description`, `critical_set_description_at_depth` [CriticalSet] |
| Lemma 4, the case `p=L`: one positive singular value `s`, and the converse | proved | `critical_diag` and `frame_index` give each member of `K` a factorization with `M U_0 = s U_L` and `M^T U_L = s U_0` for one `s` among the `r` positive singular values of `M`. `diag_critical` is the converse, with `J_p = s`. Both are part of `critical_set_description_at_depth` [CriticalSet]. The example with `s=0` at the end of the written proof shows why the value 0 is excluded. It is not a step of the proof and is not formalized |
| C2, the bounds for `J_p` | proved | `frob_le_shallow` for `p <= L`, `frob_le_deep` for `p > L`, `exists_critical_jmax`, `alignment_maximum` [AlignMax] |
| C2, finitely many values of `J_p` on `K` and the second largest value | replaced | `finite_values`, `exists_gap` [MaxStable]: there is `0 <= g < jmax` such that every member of `K` with `J_p > g` has `J_p = jmax`. Lean does not prove that `g` is itself a value of `J_p` on `K` |
| C2, asymptotic stability | proved | `GFlow.tendsto_jmax`, `near_max`, `isStable_max`, `isAsymptoticallyStable_max` [MaxStable] |
| C2, the products of the maximisers | proved | `net_of_max`, `maximiser_products` [MaxStable]. For `p>L` the latter also proves that approach to the maximising part is equivalent to convergence of `J_p` to its maximum along the early flow |
| C2, nearby points for `p>L` | proved | `nearby_deep` [Unstable] |
| C2, nearby points for `p<L`, `k>=2` | proved | `nearby_shallow` [Unstable], which moves mass between two indices |
| C2, nearby points in the remaining cases | proved | `nearby_rotate` [Unstable], which rotates one pair of singular vectors, for every `1<p<infty`, if all singular values used are below `s_1` |
| C2, no convergence to a non-maximal member | proved | `critical_set_stability` [Unstable] |

## Section 4, almost every start

The written proof uses the structure of the set `Z` where a gradient loses rank, and a flow map that preserves volume. The Lean proof uses neither. It works with a time-stepping scheme that preserves volume exactly, and with integrals along the solutions. So Lean does not prove the following statements of the section: that the divergence of the right side vanishes, that `Z` consists of pieces of type *inv* and *tr* up to a set of small dimension, that solutions cross the pieces of type *tr*, that the flow map is locally bi-Lipschitz, and that `T_N = infty` for almost every start. The rows below name what takes their place.

| Step | Status | Lean |
|---|---|---|
| (4.1) | replaced | `grad_update` [Sweep]: `G_l^0` does not depend on `W_l`. So the step that moves one layer in its steepest direction is a shear and preserves Lebesgue measure (`measurePreserving_shear`), and so do sweeps over all layers (`measurePreserving_orbit`). On bounded sets, small sweeps are almost steepest (`sweep_approx`) [Sweep], and subsequences of the scheme converge to solutions of the early flow (`sweep_limit` [GoodSolution]) |
| (4.2), the structure of `Z` | replaced | `minor Q W l` [Minor] is, up to a constant factor, the determinant of `G_l^0` compressed to a frame. It is affine in each entry of each layer (`minor_entryAffine`), equal to `1` at one point (`minor_frame`), and at most a constant times the `r`-th singular value of `G_l^0` on bounded sets (`minor_le_sval`) [Minor]. A nonzero function that is affine in each variable has locally integrable powers `abs(F)^{-b}` for `0<b<1` (`lintegral_npow_fin`, `lintegral_npow_layers` [AffineIntegrable]) |
| (4.3), volume preservation of the flow map | replaced | `pullback_null` [GoodSolution]: let `A` be a null set and `T >= 0`. For almost every start, if all early-flow solutions from it agree at time `T`, they are outside `A` at that time |
| Lemma 5, and uniqueness for almost every start | replaced | `exists_good_solution` [GoodSolution], `exists_good_family` [AlignmentPositive]: for functions `F` of this kind, from almost every start and for each `N` there is a solution along which the integrals over `[0,N]` of the powers `abs(F)^{-b}` are finite. Along it, `sdir_sens` [Sensitivity] bounds the difference of steepest directions by an integrable factor, so other solutions agree with it as long as no gradient vanishes (`curve_zero_of_integrable`, `unique_of_integrable` [EarlyUnique]). For `r >= 2` the gradients do not vanish along it (`minor_le_sq` [UniqueAE], `lintegral_half_top` [EarlyUnique]), and `early_unique_ae` [UniqueAE] gives uniqueness for all times `t >= 0`, for almost every start and `1<p<infty`. For `r = 1` Lean does not prove uniqueness for all times. It is not needed: the theorems for almost every start are proved for every solution from such a start |
| Lemma 6 | replaced | `early_alignment_positive` [AlignmentPositive]. All solutions agree with the good solution until its first zero of `f`, because the gradients are not zero while `f != 0` (`grad_ne_zero_of_frob`). If all gradients vanished at that zero, `abs(f)` would be at most a constant times the square of the remaining time (`double_zero`), and the integral of `abs(f)^{-1/2}` would be infinite (`lintegral_half_top`) |
| The case `r=1` of B3 and C3 | proved | `align_eq_of_rank_one` [LowCritical], `early_max_ae` [AlmostEvery] |

## Section 5, two layers and `p > 2`

| Step | Status | Lean |
|---|---|---|
| (5.1) | replaced | `two_grad_zero`, `two_grad_one`, `GFlow.reduced` [TwoLayer], in the coordinates `A = W_2^T U` and `B = W_1 V`, without the factors `diag(s)^{1/2}`: at almost every time `A' = Phi_p(B diag(s))` if `B diag(s) != 0`, and `B' = Phi_p(A diag(s))` if `A diag(s) != 0`. If `B diag(s) = 0`, it gives no equation for `A'`, and if `A diag(s) = 0`, none for `B'`, while (5.1) is an inclusion that holds at such times too. For all times `t >= 0` it states that `A` and `B` are Lipschitz. Lean does not prove that the other coordinates of `W` are constant while the gradient is not zero, and does not need it. They can move at times when a gradient vanishes. The example of such a path is not formalized |
| (5.2) | replaced | `power_monotone` [GapEstimates] gives the monotonicity for powers of singular values, without the factor that normalises `Phi_p`. The derivative of the pairing along two solutions is part of `curveF_deriv` [PairCurve]. Lean has no separate theorem that `Q` does not decrease for any two solutions |
| The sets `K'` as orbits | replaced | `critical_low` [LowCritical]: all members of `K` with `J_p` below the maximum satisfy one condition `LowState`, with a common bound `mu` for the gap and a common bound for the norm. Orbits and tangent spaces are not used |
| `P_c` | replaced | `Pp` [GapProjector], a product of two projections that are cut off at the gap `mu`. It is evaluated at the solution itself, not at a nearest point of `K'`. It is Lipschitz (`Lp_lipschitz`, `Pp_lipschitz`), it is of second order on the large singular part of a nearby matrix (`Pp_big_le`) [GapProjector], and nearly vanishes at nearby states (`LowState.proj_state`). For `c` of lower rank some `z != 0` satisfies `P_c z = z` (`LowState.exists_direction`) [LowState] |
| 5.1 (i), (ii) | replaced | `offdiag_sens` [GapEstimates]: for matrices with a gap in the singular values and with norms between two positive bounds, the part of `Phi_p(y) - Phi_p(y')` outside the projector is at most `C ‖y-y'‖_F`. So the operator `E(v)` is not needed |
| 5.1 (iii), (5.3) | replaced | `coercive` [GapEstimates], from the scalar inequalities `small_scalar` [GapScalar] and from `small_parts_le` [GapEstimates]: for every `eta > 0` and matrices as in the previous row, if the small singular values are small enough and the matrices are close enough, `‖P(y-y')‖_F^2 <= eta (<y-y',Phi_p(y)-Phi_p(y')> + C‖y-y'‖_F^2)`. The bound is proved directly, without derivatives of `phi` along a segment and without the explicit constant `Lam = c_0 e^{q-2}` |
| Lemma 7 | replaced | `no_trapped_pair` [TrappedPair]. The functional `curveF` is `<delta A, delta B diag(s)>`, for the differences `delta A` and `delta B` of two solutions, minus a multiple of the sum of the squared Frobenius norms of the parts of `delta A` and `delta B` outside the projectors. It is positive at the start (`pair_start` [StaticPair]). `static_pair` [StaticPair] with `outP_deriv` and `curveF_deriv` [PairCurve] shows that it grows at least like the third power of the time, while it is at most a constant times the square of the time. This replaces (5.4), (5.5), the integration by parts and the exponential growth |
| 5.3, the null set | replaced | `shadow` takes the place of the set `S_n`. It is a set of full weights `W`, not of reduced pairs `(a,b)`, and it treats all members of `K` with `J_p <= g` together, where `g` is a number below the maximum. It is closed (`isClosed_shadow`) and, for a small enough distance and `n >= 1`, a null set (`shadow_null`) [ShadowNull]. Near each state one direction is enough (`exists_lift` [LowCritical]): two different points of the set near the same state do not differ by a multiple of it, so infinitely many translates are disjoint. Fubini's theorem is not used |
| 5.3, from pairs back to weights | replaced | The set `shadow` already consists of weights, so no preimage under the map `W -> (a,b)` is needed. `exists_lift` [LowCritical] gives, for every `z`, a direction in the space of weights along which both reduced coordinates `A` and `B` change by `z`. In place of the flow map, `pullback_null` [GoodSolution] and `early_unique_ae` [UniqueAE] show, for `r >= 2` and `p > 2`, that for almost every start and every `n >= 1` no solution lies at the time `n` in the null set `shadow` that belongs to `n` (inside `early_max_two` [AlmostEvery]) |
| 5.3, conclusion: the full-rank limit for almost every start, which gives C3 and B3 | proved | `GFlow.max_or_low`, `early_max_two`, `early_max_ae`, `early_full_rank_almost_every`, `straight_line_almost_every` [AlmostEvery] |
| 5.3, no assumption on the orientation, and the crossing of `det = 0` | replaced | `early_full_rank_almost_every` and `straight_line_almost_every` [AlmostEvery] hold for almost every start in the space of all weights. So they hold for almost every start with `det(Wbar_2 Wbar_1) det(M) < 0`, and for almost every start with the opposite sign. Positivity in the determinant argument concerns the coefficients in the matched singular bases. Lean does not prove that a start with the negative sign and the stated avoidance and limit properties passes through `det = 0` at a crossing of type *tr*. It proves nothing about the type of a crossing, and no claim needs this |

## Section 6, Theorem B2

| Step | Status | Lean |
|---|---|---|
| The second largest value of `J_{2L}` on `K` | replaced | `gap_two` [Basin]: the number `(‖M‖_F^2-s_r^2)^{1/2}` is below the largest value of `J_{2L}`, and members of `K` with `J_{2L}` above it have the largest value. Lean does not prove that it is itself a value of `J_{2L}` on `K`, which is not needed |
| (6.1), and `B_{2L}` is open | proved | `basin_time`, `basin_uniform`, `isOpen_basin` [Basin]. `basin_uniform` treats the starts near `Wbar` and the residuals `M - c P` with small `c >= 0` together, so it contains the passage to the flow |
| The rescaled curves | proved | `GFlow.rescale` [Rescale], `early_flow_is_limit` [SpeedLimit]. For `1<p<infty` and positive scales tending to zero this covers every locally uniform subsequential limit and convergence of the sequence under uniqueness on nonnegative times |
| The bounds for `rho(t)` and for early times | proved | `growthBound_bounds`, `net_le_early` [Basin] |
| Conclusion for `P` and for `F` | proved | `followsLine_of_mem_basin`, `FollowsLine.loss`, `straight_line_on_basin` [Basin] |

## Section 7, Theorem B4

| Step | Status | Lean |
|---|---|---|
| (7.1) | proved | `grad_diag` [Frames], `grad_res_diag` [DiagPath], `gam_frac` [Clock] |
| (7.2) | proved | `aligned_ode` [AlignedODE], `speed_const`, `IsAlignedSolution.isFrac` [Clock] |
| Lemma 8, existence and bounds | proved | `exists_aligned` [Aligned], `aligned_defect`, `aligned_bounds` [AlignedODE] |
| Lemma 8, uniqueness | replaced | `aligned_unique` [AlignedUnique]: two solutions of this form with the same start and with `0 < u_i`, `u_i^L <= s_i` agree until the first time at which all `gam_i` vanish, which means `P = M`. The proof uses a one-sided Lipschitz bound (`field_onesided`), which also holds where single modes are complete, instead of smooth systems between the completions. The conclusion is `aligned_solution` [AlignedUnique] |
| Lemma 9, the common start, the choice of `T` with `0<T<t_h`, and the largest time `tau` | replaced | Inside `unique_before_completion` [Lemma9], for every `T` such that all `c_i<1` on `[0,T)`. The two solutions agree at `t=0`, the set of times in `[0,T]` at which they agree is closed, and by `lemma9_local` [Lemma9] agreement at a time `t_1` in `[0,T)` extends to an interval `[t_1,c]` with `c>t_1`. So they agree on `[0,T]`. Neither `t_h>0` nor the number `tau` is needed |
| Lemma 9, (0) | replaced | `sdir_local` [SdirLocal] and `grad_lipschitz` [Lemma9] give the needed bounds near one time, and `unique_before_completion` continues from there. Instead of smooth spectral projections, `small_vectors` [Cutoff] bounds the overlap of the frame with the singular vectors for small singular values |
| Lemma 9, (a) | replaced | The off-diagonal blocks are measured by `X - R X R'` with the reflections `R`, `R'` in the frames (`refl` [Cutoff]). Near one time, the off-diagonal part of the steepest direction is at most a constant times that of the gradient (`sdir_local` [SdirLocal], from `half_defect_le` and `power_offdiag` [PowerLocal]). With `grad_conjL` [BlockGrad] the solution stays block diagonal. This is a step inside `lemma9_local` [Lemma9] |
| Lemma 9, (b) and (c) | replaced | `lemma9_local` [Lemma9] does both parts in one step. The `22` block of the gradient is bounded in `grad_block` [BlockGrad], with the exponent `2L-1`. For block diagonal gradients near one time, `sdir_local` [SdirLocal], from `power_block` [PowerLocal], bounds the distance between the steepest directions of the solution and of the aligned solution. So the difference of the two solutions satisfies one linear differential inequality, and `curve_zero` [Lemma9] shows that it is zero. Lean does not treat the `r x r` blocks as a smooth system |
| Lemma 9 | proved | `unique_before_completion` [Lemma9] |
| B4, `z` constant: the error is `O(eps)` | proved | `exact_rate` [ExactRate], with `certificate_all` [Basin] for `t_0 = 0`, `growthBound_aligned`, `line_shift` and `sig_pow` [ExactRate] |
| (7.3) | replaced | `IsFrac.clock_rel` [Clock], an exact relation between the clocks of two modes before completion. The leading term with the remainder `O(eps^{beta+L})` is not proved |
| Upper bound for `t<=t_*`, and (7.4) | replaced | `rate_scalar` [RateScalar]. The largest and the smallest fraction enclose `t/sigma`, up to order `eps^{L/(2L-1)}`, where `sigma = ‖M‖_F^{1/L}`. So the norming functional and the integral (7.4) are not needed. The bound `O(eps)` in (7.4) is not proved |
| Upper bound for `t>=t_*` | replaced | `misalign_le`, `aligned_facts` [ExactRate] and `certificate_all` [Basin] with `t_0 = t_*`, inside `exact_rate` [ExactRate]. The written proof has `rho(t) = (t+O(eps))^L`. Lean allows a shift of the time of order `eps^{L/(2L-1)}` (`line_shift` [ExactRate]), which gives the same bound for the error |
| Lower bound | replaced | The last part of `rate_scalar` [RateScalar], and `exact_rate` [ExactRate]: at the time `t_*` the distance from `P` to `min(1, t_*^L/‖M‖_F) M` is at least a positive constant times `eps^{L/(2L-1)}`. The bound for the distance to `lambda M` for every real `lambda` is not stated separately |

The remarks after Lemma 9 are not used. The first says why the argument is limited to `p = 2L`. The second gives a shorter argument for a special case of the lemma, and `unique_before_completion` covers that case.

## Section 8, Theorem C4

| Step | Status | Lean |
|---|---|---|
| (i), the clock | proved | `integrable_clockRate`, `modeClock_props`, `IsFrac.exists_completion`, `IsFrac.exists_clock` [ModeClock] |
| (i), completion times and their order | replaced | `completion_times`, `modes_complete_in_order` [ModeOrder]. The limits of the completion times are given by one continuous function that is strictly increasing in the limits of `S` |
| (ii) | replaced | `clockRate_eq`, `clock_ge`, `clock_le`, `one_at_a_time_core`, `modes_one_at_a_time` [OneAtATime]. The two inequalities for the clock take the place of the expansion near `0`. Lean proves that the other fractions tend to `0`, which is the claim, and not the orders `O(eps)` and `O(eps^{1-(s_i/s_1)^kappa})` |
| (iii), diagonal solutions exist | proved | `diag_ode`, `exists_diag` [DiagEarly]. The solution comes from the time-stepping scheme inside the space of diagonal weights, for all times and every diagonal start |
| (iii), the invariant region | replaced | `region_flow` [DiagRegion], for starts strictly inside the region: if `1/2 < v_{l,j} < 1` for all `l` and `abs(v_{l,i}) < delta` for all `l` and all `i != j` at time `0`, then after division by `t` the entries `j` tend to `1` and all other entries tend to `0`. The bounds for the speeds are `dominant_entry`, `region_ratio` [DiagEarly], `region_constants` [DiagRegion] and `region_rate` [DiagonalStarts]. The open set in `modes_diagonal_starts` [DiagonalStarts] also imposes strict layer norm bounds below one. The tuple supported on mode `j` with coefficient `3/4` in every layer witnesses nonemptiness, including when `r=1`. Lean does not prove that the closed region, with starts on the faces `v_{l,j} = 1/2`, `v_{l,j} = 1` or `abs(v_{l,i}) = delta`, is forward invariant |
| (iii), instability | proved | `single_critical`, `not_stable_of_nearby` [DiagonalStarts] |
| (iv), the solution that keeps the form | proved | `rankOne_steepest`, `grad_chain` [TwoModeChain], `two_mode_flow` [TwoModeFlow] |
| (iv), the scalar system | proved | `exists_arc`, `two_mode_scalar` [TwoModeScalar]. The equation is solved for `xi` alone, with `eta = C_start xi^{s_1/s_2}`. The initial values fix `C_start`. Equation (8.2) gives lower and upper bounds for `eta/xi` at each time at which `eta/xi` is at most a given number |
| (iv), the enlarged form | proved | `grad_blk` [BlockChain], `two_block_steepest`, `block_direction`, `exists_block_flow`, and `block_velocity` for the equation of `d_l` [BlockFlow] |
| (iv), the symmetry of layers `1` and `L`, and `eta = C_start xi^{s_1/s_2}` on the enlarged form | replaced | `first_block_mono` [BlockFlow]: the part of `<M,P>` in the first block does not decrease. This keeps the first block of the product from vanishing. Lean does not prove the symmetry or the relation on the enlarged form |
| (iv), the bound for `d_l` that does not depend on `k` | replaced | `block_lower` [BlockFlow], for `p > L`: for each `T > 0` and each bound for the dual norms of the gradients on `[0,T]` there is one positive number below all `d_l(T)`, for all solutions of the enlarged form with this bound and `d_l(0) > 0`. The explicit power of `t` is not stated |
| (iv), the limit `k -> 0` and the rank | proved | `rank_two_blocks`, `net_blk`, `exists_rank_two` [RankTwo], `second_solution`, `modes_rank_one_family` [RankOneFamily] |

The numerical example at the end of Section 8 is an illustration, not a step of the proof, and is not formalized.

## Section 9

This section lists what is proved, what is open, and numerical tests. The open statements are not claimed in Lean, and the numbers are not formalized. Weyl's inequality for singular values, which `proof.md` uses in Section 7, is `weyl` [Weyl].

## The supplement to Theorem A

`target.md` states three additions A1 to A3. The end of Section 1 of `proof.md` proves A2, and for `p=1` also the lower bound in A1 and the existence statement of A3. It does not treat the rest of A1 and A3 separately. This is the Lean proof of all three, for `L>=2`, `M != 0` and widths at least `r`. For `p=1` it takes another route than `proof.md`.

**One start.** For every start `Wbar` in the unit ball, `R(p,L,M;Wbar) >= R(p,L,M)` (`ratio_le_startRatio` [FixedStart]), and `R(p,L,M) >= 1` for `1<=p<=infty` (`one_le_ratio_of_one_le` [FixedStart]). So if `1<p<infty`, `p != 2L` and `M` has two distinct positive singular values, the number `c>1` of `exists_gt_one` [TheoremA] is a lower bound of `R(p,L,M;Wbar)` for all these starts at once. For `p=2L` and for equal nonzero singular values, the start `V` in the proof of the converse in Section 1 does not depend on `eps` or `delta`. Its solution reaches `M` at the time `T_p^*-eps` (`ray_solution` [FixedStart]), so `R(p,L,M;V) <= 1` (`startRatio_le` [FixedStart]). For `p=infty` the same holds for the start `Q_l Q_{l-1}^T` (`top_solution` [FixedStart]). The conclusion is `speed_limit_attained_from_fixed_start` [FixedStart].

**The bound for `p=1`.** For every finite `p>1`, `||A||_p <= ||A||_1` (`schatten_le_one` [TraceSpeed]), so a path of unit speed for `p=1` has unit speed for every finite `p>1`. The limit `p -> 1` gives the growth of each layer and the bound for the product (`tendsto_schatten_one`, `speed_one_of_hasUnitSpeed`, `net_le_of_unitSpeed`, `speedLimit_le_of_hit` [TraceSpeed]).

**Attainment for `p=1`.** Here `T_1^* = sum_i s_i^{1/L}` (`speedLimit_one` [TraceHit]). Take the aligned balanced start with all entries `1/r`, so that each layer has trace norm one, and small `eps>0`. For finite `p>1` let `u` be the entries of an aligned balanced solution from `eps` times this start. As long as `P != M`, at almost every time the derivatives `u_i'` are nonnegative and the sum of `(u_i')^p` is 1, so the sum of the `u_i'` is at least 1 (`one_le_sum_dir` [TraceHit]). Since `u_i <= s_i^{1/L}`, all `u_i` equal `s_i^{1/L}` at the time `T_1^*-eps`, for every such `p` (`aligned_hits` [TraceHit]). The columns of `Q_0` and `Q_L` are singular vectors for all `r` positive singular values of `M`, so the product is then `M`. For `p_n = 1+1/(n+1)` a subsequence of these solutions converges at every time `t>=0`, and the limit solves the flow for `p=1` (`exists_limit_flow_one` [TraceFlow], with the energy form `flow_one_of_energy` [TraceFlow]). The limit has the product `M` at the time `T_1^*-eps` (`trace_solution` [TraceHit], with `net_diag` [Frames]). The conclusion is `trace_norm_attains_speed_limit` [FixedStart].

**Exact speed.** A maximiser of `<G,X>` over the unit ball has norm one if `G != 0` (`steepest_norm_eq_one` [FixedStart]). If a locally absolutely continuous path whose layers start with norm at most `eps` and have speed at most one at almost every time reaches `M` at the time `T = T_p^*-eps`, the product bound is an equality, so every layer has norm `T_p^*` at the time `T`. A matrix `G` with `<G,W_l(T)> = ||W_l(T)||_p` and `<G,Y> <= ||Y||_p` for all `Y` (`exists_dual` [FixedStart]) shows that `<G,W_l>` grows by at least `T` on `[0,T]`, while its derivative is at most `||dW_l/dt||_p <= 1`. So the speed is one at almost every time in `[0,T)` (`exact_speed_of_hit` [FixedStart]). The attaining solutions are collected in `attaining_solution`, and the conclusion is `attained_at_exact_unit_speed` [FixedStart].

## The summary theorem

`schatten_time_optimal` [Summary] combines `speed_limit`, `speed_limit_attained_iff`, `straight_line_almost_every` and `straight_line_on_basin`. For its last part the starts are taken in the intersection of the basin with the open unit ball. This set is not empty, because the basin contains all positive multiples of its members.
