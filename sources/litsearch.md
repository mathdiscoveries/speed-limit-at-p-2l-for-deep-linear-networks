# Search log

> This package omits the external scripts described here.

Claim: The exponent p = 2L at which Schatten-p descent on deep linear networks attains its speed limit
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Restatements

Original terms: layerwise Schatten-p steepest descent flow dW_l/dt in argmax_{||X||_p<=1} <-grad_l F, X>, F = (1/2)||M - W_L...W_1||_F^2, 1<p<infinity, L>=2, rank M = r, hidden widths >= r, starts eps*Wbar with eps->0. Claim: hitting time / ||M||_{p/L}^{1/L} -> 1 iff p = 2L or s_1 = ... = s_r; at p = 2L, P(t) -> min(1, t^L/||M||_F) M for all starts in an open basin (full measure if L = 2 or r = 1).

### Restatement A (geometric control / Finsler geometry)

Map: weights W -> state of a driftless system on a product of matrix spaces; unit Schatten-p ball in every layer -> control set; P(W) -> end-point map; ||M||_{p/L}^{1/L} -> minimum time from 0 to the fibre P = M. Statement: the greedy steepest-descent feedback u in argmax_U <-dF, u> is asymptotically time-optimal for transfer from eps-neighbourhoods of 0 to the fibre P = M iff p = 2L or all nonzero singular values of M are equal. Quantifiers: fixed 1<p<infinity, fixed M, infimum over starts in the eps-ball, eps->0 then tolerance delta->0. Search terms: minimum time, Finsler gradient flow, steepest descent geodesic, normalized gradient flow, Schatten norm.
Status: exact for the hitting-time statement; that a general theorem of the form "gradient curves are geodesics iff an eikonal equation holds" specializes is an uncertain search lead.

### Restatement B (Banach space / multilinear functional analysis)

Map: early phase -> normalized flow of the L-linear form <M, W_L...W_1> on the product of unit balls of the Schatten classes S_p; critical points V_l = Phi_p(G_l(V)) -> l^p-singular vectors (duality map of S_p); sup J_p -> dual norm of M in the Hoelder factorization S_{p/L} = S_p...S_p, equal to ||M||_{(p/L)'} for p>L and ||M||_infinity for p<=L. Statement: the duality-map flow reaches a norming element with P proportional to M exactly if p/L = 2 (the self-dual Hilbert-Schmidt exponent) or the singular values are equal, from almost every start if L = 2 or r = 1. Search terms: nonlinear power method for matrix p-norms, l^p-singular vectors of tensors, duality map, Hoelder equality in Schatten classes, global maximizer from almost every start.
Status: exact for the early flow and J_p; the step from the early flow to the full descent flow is not part of this language, so hits are search leads.

### Outcomes of the restatement searches

- A: Google Scholar, query "time-optimal steepest descent Finsler gradient flow minimum time Schatten norm matrix product factorization": 0 records. Google Scholar, query "gradient curves are geodesics time-optimal normalized steepest descent flow matrix product Finsler": 10 records, all Finsler optimal control, orbital transfer or quantum-control landscapes by title; none on Schatten balls or matrix products. OpenAlex, query "minimum time control Schatten norm ball bilinear matrix factorization steepest descent feedback": 6 records, unrelated by title.
- B: CORE, query "lp singular vectors multilinear form Schatten classes duality map flow global maximizer": 10 records after two HTTP 429 refusals; nearest by title is "Duality Mapping for Schatten Matrix Norms" (the duality map itself, no flow). Google Scholar, query "nonlinear power method lp singular vectors tensor global maximizer almost every starting point": 9 records. The results found treat nonnegative tensors (Perron-Frobenius) or convergence to some critical point, not to the global maximizer from almost every start for signed forms. None specializes to the claim.

## Web searches (WebSearch tool; times not recorded)

| query | outcome |
|---|---|
| Schatten-p steepest descent deep linear networks p = 2L critical exponent singular value learning order | 9 results, none with the claim |
| Power Steepest Mirror Flow ... Moshtaghifar Garrod Schmidt Thrampoulidis | paper record found (C1) |
| time-optimal steepest descent flow matrix factorization Schatten norm minimum time straight line trajectory small initialization | 10 results, C3 nearest |
| steepest flow deep linear network Schatten norm "2L" all singular values learned simultaneously depth threshold unaligned initialization | 10 results, none with the claim |
| Muon flow deep linear network random initialization alignment proof global convergence layerwise normalized steepest descent | 10 results, C3 nearest |
| steepest descent / normalized gradient flow product of matrices minimal time lower bound deep linear | 10 results, none with a minimum-time bound |
| higher-order power method flow lp-norm singular vectors tensors global maximizer Schatten Hoelder | 10 results, none with the Schatten product form |
| Moshtaghifar Thrampoulidis Garrod Schmidt extended version neural collapse phase transition | extended version not found |

Reading depth: for works marked full_text in novelty.json the full text was obtained; abstract or introduction, theorem statements and assumptions were read or searched there. Long appendix proofs were not checked line by line.

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T12:30:23Z | oeis |  |  | Schatten norm | 0 | 0 | records/20261225T123023Z-oeis-schatten-norm.json |
| 2026-12-25T12:30:23Z | hexagon |  |  | Schatten-p steepest descent deep linear networks singular value dynamics | 0 | 0 | records/20261225T123023Z-hexagon-schatten-p-steepest-descent-deep-linear.json |
| 2026-12-25T12:30:23Z | arxiv |  |  | all:"Schatten" AND all:"deep linear" AND all:"steepest descent" | 0 | 0 | records/20261225T123023Z-arxiv-all-schatten-and-all-deep-linear-and-all.json |
| 2026-12-25T12:30:23Z | scholar |  | novelty | time-optimal steepest descent Finsler gradient flow minimum time Schatten norm matrix product factorization |  | 0 | records/20261225T123023Z-scholar-time-optimal-steepest-descent-finsler-gr.json |
| 2026-12-25T12:30:23Z | zbmath |  |  | Schatten norm steepest descent flow |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T12:30:23Z | openalex |  |  | Schatten-p steepest descent deep linear network | 142 | 10 | records/20261225T123023Z-openalex-schatten-p-steepest-descent-deep-linear.json |
| 2026-12-25T12:30:24Z | scholar |  | novelty | Schatten-p steepest descent deep linear networks small initialization mode order Muon |  | 10 | records/20261225T123024Z-scholar-schatten-p-steepest-descent-deep-linear.json |
| 2026-12-25T12:30:25Z | openalex |  |  | Power Steepest Mirror Flow deep linear networks | 2866 | 10 | records/20261225T123025Z-openalex-power-steepest-mirror-flow-deep-linear-n.json |
| 2026-12-25T12:30:24Z | arxiv |  |  | all:Muon AND all:"deep linear networks" | 3 | 3 | records/20261225T123024Z-arxiv-all-muon-and-all-deep-linear-networks.json |
| 2026-12-25T12:30:23Z | datacite |  |  | Thrampoulidis AND (Schatten OR "steepest descent" OR Muon) | 2 | 2 | records/20261225T123023Z-datacite-thrampoulidis-and-schatten-or-steepest-d.json |
| 2026-12-25T12:30:24Z | zbmath |  |  | nonlinear power method singular vectors tensor global convergence l^p |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T12:30:24Z | hexagon |  |  | Muon spectral gradient flow deep matrix factorization mode order small initialization | 0 | 0 | records/20261225T123024Z-hexagon-muon-spectral-gradient-flow-deep-matrix.json |
| 2026-12-25T12:30:30Z | arxiv |  |  | all:"steepest descent" AND all:"time-optimal" AND all:norm | 1 | 1 | records/20261225T123030Z-arxiv-all-steepest-descent-and-all-time-optima.json |
| 2026-12-25T12:30:33Z | datacite |  |  | Schatten AND "deep linear" AND (descent OR flow) | 0 | 0 | records/20261225T123033Z-datacite-schatten-and-deep-linear-and-descent-or.json |
| 2026-12-25T12:31:22Z | scholar |  | novelty | nonlinear power method lp singular vectors tensor global maximizer almost every starting point |  | 9 | records/20261225T123122Z-scholar-nonlinear-power-method-lp-singular-vecto.json |
| 2026-12-25T12:31:23Z | scholar |  | novelty | gradient curves are geodesics time-optimal normalized steepest descent flow matrix product Finsler |  | 10 | records/20261225T123123Z-scholar-gradient-curves-are-geodesics-time-optim.json |
| 2026-12-25T12:31:22Z | openalex |  |  | minimum time control Schatten norm ball bilinear matrix factorization steepest descent feedback | 6 | 6 | records/20261225T123122Z-openalex-minimum-time-control-schatten-norm-ball.json |
| 2026-12-25T12:31:25Z | scholar |  | novelty | "deep linear" "Schatten" steepest flow straight line trajectory end-to-end matrix from small initialization |  | 4 | records/20261225T123125Z-scholar-deep-linear-schatten-steepest-flow-strai.json |
| 2026-12-25T12:31:25Z | openalex |  |  | matrix p-norm nonlinear power method singular vectors multilinear form global convergence | 1743 | 10 | records/20261225T123125Z-openalex-matrix-p-norm-nonlinear-power-method-sin.json |
| 2026-12-25T12:31:28Z | openalex |  |  | spectral steepest flow deep matrix factorization uniform growth singular values | 249 | 10 | records/20261225T123128Z-openalex-spectral-steepest-flow-deep-matrix-facto.json |
| 2026-12-25T12:34:45Z | openalex |  |  | Schattor Schatten-family methods for deep learning optimization | 5 | 5 | records/20261225T123445Z-openalex-schattor-schatten-family-methods-for-dee.json |
| 2026-12-25T12:34:45Z | zbmath |  |  | deep linear networks gradient flow | 52 | 10 | records/20261225T123445Z-zbmath-deep-linear-networks-gradient-flow.json |
| 2026-12-25T12:34:45Z | core |  | novelty | lp singular vectors multilinear form Schatten classes duality map flow global maximizer | 21079184 | 10 | records/20261225T123445Z-core-lp-singular-vectors-multilinear-form-sch.json |
| 2026-12-25T12:34:45Z | datacite |  |  | Moshtaghifar OR (Garrod AND linear AND networks) | 6 | 6 | records/20261225T123445Z-datacite-moshtaghifar-or-garrod-and-linear-and-ne.json |
| 2026-12-25T12:36:09Z | arxiv |  |  | au:Moshtaghifar | 1 | 1 | records/20261225T123609Z-arxiv-au-moshtaghifar.json |
| 2026-12-25T12:36:09Z | openalex |  |  | cites:W7101885942 | 32 | 32 | records/20261225T123609Z-openalex-cites-w7101885942.json |
| 2026-12-25T12:36:09Z | openalex |  |  | cites:W7125917658 | 6 | 6 | records/20261225T123609Z-openalex-cites-w7125917658.json |
| 2026-12-25T12:36:09Z | openalex |  |  | Moshtaghifar mirror flow steepest deep linear networks neural collapse | 0 | 0 | records/20261225T123609Z-openalex-moshtaghifar-mirror-flow-steepest-deep-l.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | https://opt-ml.org/papers/2026/paper126.pdf | Power Steepest Mirror Flow: Disentangling Mirror and Steepest Geometries in Deep Linear Networks | relative | For steepest flow (m = 2), the emergence and ordering thresholds are s = L and s = 2L, respectively. [...] Moving beyond whitened inputs and spectrally aligned initialization is an important next step. |
| C2 | web | arXiv:2603.02064 | Never Saddle for Reparameterized Steepest Descent as Mirror Flow | relative | Lemma 4.13. For L >= 2 and lambda = 0, we have: if m = q(L-1)/L = 1 [...]; Initialize a deep diagonal reparameterization such that it is lambda - L_p-balanced |
| C3 | web | arXiv:2602.06385 | Uniform Spectral Growth under Factor-wise Gradient Orthogonalization in Low-Rank Matrix Factorization | relative | Theorem 4.1 describes simultaneous quadratic growth until each singular value reaches its target. Smaller values are learned earlier while larger ones continue to grow. |
| C4 | web | arXiv:2603.00742 | To Use or not to Use Muon: How Simplicity Bias in Optimizers Matters | relative | Assumption B.1. We assume Sigma_xx = I and the joint diagonalizability of Sigma_yx, U_0 and V_0. [...] Spectral gradient flow learns all principal components with the same speed, at the same time. |
| C5 | datacite | arXiv:2510.22980 | How Muon's Spectral Design Benefits Generalization: A Study on Imbalanced Data | relative | Proposition 4. Assume k = d, L >= 2, and suppose Ass. 1 holds. Let weights be initialized as W_0^0 = e^{-delta} Q_1 V^T, W_0^l = e^{-delta} Q_{l+1} Q_l^T, W_0^{L-1} = e^{-delta} U Q_{L-1}^T |
| C6 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/kl99-9909094-qswe-dqc1-complete/TARGET.md | kl99 9909094 qswe dqc1 complete | irrelevant | Knill-Laflamme (1999/2001) - DQC1-Completeness of Quadratically Signed Weight Enumerators (estimate_dqc1) |
| C7 | web | arXiv:2610.04249 | Optimizer Geometry Sets the Pace: Spectral Learning Dynamics in Matrix Factorization | relative | Assumption 2 does not claim that arbitrary training trajectories become aligned with the target. It restricts the analysis to a canonical invariant subspace in which exact mode dynamics can be derived. |
| C8 | scholar | arXiv:2610.16868 | From Parallel to Sequential: Small-Batch Noise Restores Simplicity Bias of Muon | relative | We formalize this mechanism for deep linear models by deriving the effective continuous dynamics of noisy spectral descent. |
| C9 | openalex | arXiv:2606.30509 | Muon learns balanced solutions in matrix factorization without slow saddle-to-saddle dynamics | relative | Though we do not rigorously prove these claims, we support all of them with quantitative calculations [...] Muon instead learns all the top singular vectors of M* at the same rate, and they saturate in order of increasing (rather than decreasing) singular value. |
| C10 | openalex | arXiv:2608.05136 | The Loss Does Not See the Basis, but Adam Does | relative | We show that any algorithm using only the current gradient and respecting rotational symmetry amounts to a left-preconditioner depending only on the gradient's Gram matrix. |
| C11 | openalex | arXiv:2606.08388 | The Spectral Dynamics and Noise Geometry of Muon | relative | In an underdetermined regression model, we derive exact singular-value dynamics for continuous-time Muon and identify a measurement-dependent condition under which the normalized spectrum moves toward equal nonzero singular values. |
| C12 | openalex | arXiv:2611.05022 | Finite Spectral Depth Controls Gaussian Entrance Rank and Avoidance of the First Gradient-Flow Saddle | relative | we study continuous-time dynamics that applies a finite number of Newton-Schulz iterations to the normalized matrix gradient (Muon). We show that the number of Newton-Schulz steps can change the rank selected during the early stages of training |
| C13 | openalex | arXiv:2601.13474 | Preconditioning Benefits of Spectral Orthogonalization in Muon | relative | Our analysis reveals that the Muon dynamics decouple into a collection of independent scalar sequences in the spectral domain, each exhibiting similar convergence behavior. |
| C14 | openalex | arXiv:2606.15702 | Schattor: Schatten-family methods for deep learning optimization | irrelevant | We establish dimension-free stationarity guarantees for methods in the Schattor family for stochastic matrix optimization problems via a novel matrix martingale moment bound. |
| C15 | web | arXiv:2606.15268 | When to use what Schatten-p norm in deep learning? | irrelevant | Even when the natural problem geometry is the Schatten-infinity norm, smaller Schatten-p geometries can be favorable, specifically in the low-dimensional regime [...] This conclusion follows from a new noise-robust acceleration result for the SODA framework for p > 2. |
| C16 | openalex | arXiv:2606.13867 | Muon^p: Muon with Fractional Spectral Powers | irrelevant | Theorem 2.1. For any real number p in (0,1) let q = 1 + 1/p. [...] the maximum value of <G, M> among n x n matrices M with \|\|M\|\|_q bounded is attained by a scalar multiple of U S^p V^T. |
| C17 | web | arXiv:2409.20325 | Old Optimizer, New Norm: An Anthology | relative | Proposition 7 (Steepest descent under the modular norm); We list the solution for different vector l_p norms and Schatten S_p norms. The Schatten S_p norm of a matrix returns the l_p norm of its vector of singular values. |

## Unavailable

- core: the external script exit 4 at 2026-12-25T12:30:30Z: "request failed: HTTP 429 (X-RateLimit-Retry-After: 2026-12-25T12:31:30+0000)"
- core: the external script exit 4 at 2026-12-25T12:31:52Z: "request failed: HTTP 429 (X-RateLimit-Retry-After: 2026-12-25T12:32:52+0000)"

## Not searched

- MathSciNet and paywalled print monographs on Finsler geometry, geometric control and nonlinear eigenvalue problems: no subscription access; only indexed web, zbMATH, OpenAlex, Scholar and CORE records were queried.
- Unindexed seminar notes, talks, and submissions under review without a public preprint, including the "extended version" announced in the Power Steepest Mirror Flow paper (no public copy found).
- Full texts of the citing works whose abstracts concern LLM or ViT practice, LoRA or parameter-efficient fine-tuning, row normalization or schedule-free training: abstracts read only.
- Semantic Scholar: the query timed out behind the shared rate gate and returned nothing.
- First zbMATH queries returned "no results found" (HTTP 404 from the API); one later zbMATH query succeeded.
