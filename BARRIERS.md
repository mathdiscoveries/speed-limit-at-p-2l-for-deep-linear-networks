# Formalization Status (`SchattenPDeepLinearCriticalExponents`)

**Remaining barriers: 0 of 28 compared theorems. External hypotheses: 0.**

All 28 theorems in `comparator.json` are proved without a cited hypothesis. The proofs contain no `sorry` and no `native_decide`, and use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `SchattenPDeepLinearCriticalExponents/Verify.lean` prints the axioms of each declaration explicitly listed in that file.

| # | Compared theorem | Status | Module with the proof |
|---|---|---|---|
| 1 | `schatten_time_optimal` | proved | `Summary` |
| 2 | `speed_limit` | proved | `SpeedLimit` |
| 3 | `speed_limit_attained_iff` | proved | `TheoremA` |
| 4 | `steepest_direction_unique` | proved | `SpeedLimit` |
| 5 | `solutions_exist` | proved | `SpeedLimit` |
| 6 | `early_flow_is_limit` | proved | `SpeedLimit` |
| 7 | `aligned_solution` | proved | `AlignedUnique` |
| 8 | `certificate` | proved | `Certificate` |
| 9 | `straight_line_on_basin` | proved | `Basin` |
| 10 | `straight_line_almost_every` | proved | `AlmostEvery` |
| 11 | `exact_rate` | proved | `ExactRate` |
| 12 | `unique_before_completion` | proved | `Lemma9` |
| 13 | `early_alignment_positive` | proved | `AlignmentPositive` |
| 14 | `early_negative_alignment_ends` | proved | `EarlyNegative` |
| 15 | `early_alignment_monotone` | proved | `EarlyMonotone` |
| 16 | `critical_set_description` | proved | `CriticalSet` |
| 17 | `critical_set_description_at_depth` | proved | `CriticalSet` |
| 18 | `alignment_maximum` | proved | `AlignMax` |
| 19 | `critical_set_stability` | proved | `Unstable` |
| 20 | `maximiser_products` | proved | `MaxStable` |
| 21 | `early_full_rank_almost_every` | proved | `AlmostEvery` |
| 22 | `modes_complete_in_order` | proved | `ModeOrder` |
| 23 | `modes_one_at_a_time` | proved | `OneAtATime` |
| 24 | `modes_diagonal_starts` | proved | `DiagonalStarts` |
| 25 | `modes_rank_one_family` | proved | `RankOneFamily` |
| 26 | `speed_limit_attained_from_fixed_start` | proved | `FixedStart` |
| 27 | `trace_norm_attains_speed_limit` | proved | `FixedStart` |
| 28 | `attained_at_exact_unit_speed` | proved | `FixedStart` |

## Outside the compared theorems

- For `L ≥ 3` layers, a target `M` of rank at least 2 and all widths at least `rank M`, the package does not settle whether the product follows the straight line at `p = 2L` from almost every start. For these cases `straight_line_on_basin` gives a nonempty open set of starts.
- The rate of convergence to the straight line is proved only for aligned balanced starts (`exact_rate`).
- That a finite exponent `p > 1` attains the speed limit is a statement about the best starts as they tend to zero (`speed_limit_attained_iff`, `speed_limit_attained_from_fixed_start`), not about every small start.
- Time is continuous. Descent with a positive step size is not treated.
