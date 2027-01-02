# Schatten-p steepest descent on deep linear networks: when is the universal speed limit attained?

Self-posed problem; no published conjecture is being quoted.

## Summary and scope

Among finite `p>1`, the universal speed limit for training a deep linear network by layerwise Schatten-`p` steepest descent from vanishing starts is attained exactly at `p=2L`, unless all nonzero singular values of the target `M` are equal (Theorem A).

At `p=2L`:
* **Proved:** every solution follows the straight line `min(1,t^L/||M||_F)M` in the limit `eps->0+`, for almost every start if `L=2` or `rank M=1`, and for a nonempty open set of starts (explicit sufficient condition) for every `L` and every rank (Theorem B).
* **Not proved here:** whether almost every start has this property when `L>=3` and `rank M>=2`. Nothing below claims it.

## Setting

Fix `L >= 2`, dimensions `h_0,...,h_L >= 1`, and `M` in `R^{h_L x h_0}` of rank `r >= 1` with positive singular values `s_1 >= ... >= s_r > 0`, `min_{1<=l<=L-1} h_l >= r`, and compact SVD `M = U diag(s) V^T`. Weights `W = (W_1,...,W_L)`, `W_l` in `R^{h_l x h_{l-1}}`, `P(W) = W_L...W_1`, `F(W) = (1/2)||M-P(W)||_F^2`, `G_l = -grad_{W_l}F`. `||.||_p` is the Schatten-p norm (a quasi-norm if `p<1`), `||.||_infty` the operator norm. For `1<p<infty`, `q=p/(p-1)`. The exponent `p` of the flow satisfies `1<p<infty` throughout, except where a statement names `p=1`, `p=infty` or a range that contains one of them; exponents below 1 occur only in norms such as `||P||_{p/L}` and `||M||_{p/L}`.

* **Flow.** `W` is absolutely continuous and `dW_l/dt in argmax_{||X||_p<=1} <G_l,X>` for all `l` and a.e. `t>=0`. For `1<p<infty` and `G != 0` with compact SVD `G=A diag(g)B^T` (`A` and `B` have `k>=1` orthonormal columns each, and all `g_i>0`) the maximiser is unique: `Phi_p(G) = A diag(g^{1/(p-1)})B^T / ||g^{1/(p-1)}||_p`. If `G_l=0` every `X` in the unit ball is allowed.
* **Start.** `W_l(0)=eps*Wbar_l`, `||Wbar_l||_p<=1`. The start scale `eps` is positive throughout: `eps->0` means `eps->0+`, every sequence `eps_n->0` of start scales has `eps_n>0`, and "`eps` small" means `0<eps<eps_0` for some `eps_0>0`, which may depend on `p,L,M`, the dimensions, `Wbar` and the other quantities fixed before it. `P^eps(t)` denotes the product along a solution.
* **Speed limit.** `T_p^* = ||M||_{p/L}^{1/L}` (`= ||M||_infty^{1/L}` for `p=infty`).
* **Hitting time.** `T_eps(delta;Wbar)` is the infimum of `t>=0` with `||M-P^eps(t)||_F <= delta||M||_F`, over all solutions from `eps*Wbar`.
* **Alignment functional.** `J_p(W) = <M,P(W)> / prod_l ||W_l||_p` (all `W_l != 0`).
* **Early flow.** The same inclusion with `G_l` replaced by `G_l^0(W) = grad_{W_l}<M,P(W)>`. (For `1<p<infty` it describes `W(eps t)/eps` as `eps->0+`: for every sequence `eps_n>0` with `eps_n->0` and every choice of solutions, a subsequence of `W^{eps_n}(eps_n t)/eps_n` converges locally uniformly, and every locally uniform subsequential limit is a solution of the early flow from `Wbar`. If the early-flow solution from `Wbar` is unique, `W(eps t)/eps` converges to it.)
* **Basin.** For `L<p<infty` let `J_p^max = (sum_i s_i^{p/(p-L)})^{(p-L)/p}`. `B_p` is the set of `Wbar` such that along every early-flow solution from `Wbar`, `J_p` tends to `J_p^max`. For `p=2L`, `J_{2L}^max = ||M||_F`.
* **Aligned balanced start.** `Wbar_l = Q_l diag(w_1,...,w_r) Q_{l-1}^T`, all `w_i>0`, `Q_0=V`, `Q_L=U`, `Q_l` with `r` orthonormal columns.
* **Aligned balanced solution.** A solution of the flow with `W_l(t)=Q_l diag(u_1(t),...,u_r(t))Q_{l-1}^T`, the same `u` in all layers. If `1<p<infty`, then from `eps` times an aligned balanced start, `eps>0` small, there is exactly one solution of this form until `P=M`.

**Convention.** `Phi_p` is continuous on `G != 0`; for `p>2` it can fail to be locally Lipschitz at matrices `G != 0` where the rank drops, and at `G=0` the inclusion is set-valued. So a start may have several solutions. "Every solution" is meant literally; statements about one particular solution say "there is a solution" or name the class of solutions.

## Background fact (easy half)

For `1<p<=infty`, every locally absolutely continuous path with `||dW_l/dt||_p<=1` almost everywhere and `||W_l(0)||_p<=eps` has `||P(t)||_{p/L} <= (eps+t)^L`, so `P(T)=M` forces `T >= T_p^*-eps`. At `p=2L`, `F(W(t)) >= (1/2)(max(0,||M||_F-(eps+t)^L))^2`.

## Theorem A (which p attains the speed limit)

Let `1<p<infty` and `R(p,L,M) = liminf_{delta->0+} liminf_{eps->0+} inf_{||Wbar_l||_p<=1} T_eps(delta;Wbar)/T_p^*`. Then `R(p,L,M) = 1` if and only if `p=2L` or `s_1=...=s_r`. In particular, if `M` has two distinct positive singular values and `p != 2L`, there is `c(p,L,M)>1` with `R >= c(p,L,M)`. For `p=infty` the corresponding quantity equals 1 for every `M`.

## Supplement to Theorem A (one start, p = 1, exact speed)

In `R(p,L,M)` the start `Wbar` may change with `eps` and `delta`. For one start `Wbar` with `||Wbar_l||_p<=1` for all `l`, which stays the same, let `R(p,L,M;Wbar) = liminf_{delta->0+} liminf_{eps->0+} T_eps(delta;Wbar)/T_p^*`.

**A1 (one start).** For `1<=p<=infty` every such start has `R(p,L,M;Wbar) >= 1`. For `1<p<infty` the infimum of `R(p,L,M;Wbar)` over these starts is 1 if and only if `p=2L` or `s_1=...=s_r`. If one of the two holds, some start has `R(p,L,M;Wbar) = 1`. If neither holds, some number `c>1`, which may depend on `p`, `M` and the widths, is at most `R(p,L,M;Wbar)` for every such start.

**A2 (the endpoint p = 1).** For `p=1` every locally absolutely continuous path with `||dW_l/dt||_1<=1` almost everywhere and `||W_l(0)||_1<=eps` has `T >= T_1^*-eps` if `P(T)=M`. The limit is attained for every `M`: `R(1,L,M) = 1`, and some start `Wbar` with `||Wbar_l||_1<=1` for all `l` has `R(1,L,M;Wbar) = 1`. So the condition `p>1` in Theorem A is needed: at `p=1` its equivalence is false if `M` has two distinct positive singular values.

**A3 (exact speed).** Let `1<=p<=infty`. Along every solution of the flow, at almost every `t>=0`, each layer with `G_l != 0` has `||dW_l/dt||_p = 1`. If `p=1`, `p=infty`, `p=2L` or `s_1=...=s_r`, there is one start `Wbar` with `||Wbar_l||_p<=1` for all `l` such that for every small `eps>0` some solution from `eps*Wbar` has `P(T_p^*-eps) = M` with `T_p^*-eps > 0`, and `||dW_l/dt||_p = 1` for all `l` at almost every `t` in `[0,T_p^*-eps)`.

## Theorem B (p = 2L)

**B1 (certificate).** Let `p=2L`, let `W` be any solution of the flow from any start, and let `t_0>=0` satisfy `W_l(t_0)!=0` for all `l`. Put `rho(t)=prod_l (t-t_0+||W_l(t_0)||_{2L})`. Then
`Psi(t) = (<M,P>-||P||_F^2/2)/rho + rho/2` is nondecreasing on `[t_0,infty)`, and whenever `t>=t_0`, `rho(t)<=||M||_F`,
`||P(t) - rho(t)M/||M||_F||_F^2 <= 2 rho(t)^2 (1 - J_{2L}(W(t_0))/||M||_F)`.

**B2 (straight-line convergence on the basin).** `B_{2L}` is open and contains every `Wbar` with `J_{2L}(Wbar) > (||M||_F^2-s_r^2)^{1/2}`. For every `Wbar` in `B_{2L}` and every choice of solutions,
`sup_{t>=0} ||P^eps(t) - min(1,t^L/||M||_F)M||_F -> 0` as `eps->0+`, and in the same limit `F(W^eps(t)) -> (1/2)(max(0,||M||_F-t^L))^2` uniformly on `[0,infty)`.

**B3 (almost every start).** If `r=1` (any `L>=2`), or if `L=2` (any `r>=1`), then `B_{2L}` has full Lebesgue measure. So the convergence in B2 holds for almost every `Wbar` and every choice of solutions; no set of positive measure is exceptional, including starts with `h_0=...=h_L=r` and `det(Wbar_L...Wbar_1)det(M)<0`.

**B4 (exact rate on aligned balanced starts, every solution).** Let `p=2L`, `r>=2`, let `Wbar` be aligned balanced, and for each `eps>0` let `P^eps` belong to any solution of the flow from `eps*Wbar`. Let `e(eps)=sup_{t>=0}||P^eps(t)-min(1,t^L/||M||_F)M||_F`.
* If `w_i^L/s_i` is not the same for all `i`, there are `0<c<C`, `eps_0>0`, independent of the chosen solutions, with `c eps^{L/(2L-1)} <= e(eps) <= C eps^{L/(2L-1)}` for `0<eps<eps_0`.
* If `w_i^L/s_i` is constant in `i`, then `e(eps)=O(eps)` as `eps->0+`.

The rate is claimed only for these starts. Moreover, for `p=2L` and `eps>0` small, every solution from `eps*Wbar` coincides with the aligned balanced one up to the first time at which some mode completes (`P=U diag(s_ic_i^L)V^T` with some `c_i=1`); no uniqueness is claimed after that time.

## Theorem C (early phase and mode order, 1<p<infty)

**C1 (all early-phase limits).** For Lebesgue-almost every start every early-flow solution satisfies `<M,P>>0` from some finite time on. If `<M,P(0)><0`, every early-flow solution reaches `<M,P>=0` within time `C(r,p,L)(|<M,P(0)>|/s_r)^{1/L}`. Along every early-flow solution, once `<M,P>>0`, `J_p` is nondecreasing and `W(t)/t` approaches the compact set `K` of `V` with `V_l=Phi_p(G_l^0(V))`. The elements of `K` are exactly `V_l = U_l Sigma U_{l-1}^T` with `U_l` having `k` orthonormal columns, `1<=k<=r`, `||Sigma||_p=1`, where for `p != L` the columns of `U_0,U_L` are matching right/left singular vectors of `M` for an index set `I` of size `k` and `Sigma_i = s_i^{1/(p-L)}/(sum_I s_j^{p/(p-L)})^{1/p}`, with `J_p = (sum_I s_i^{p/(p-L)})^{(p-L)/p}`; for `p=L`, `M U_0 = s U_L` and `M^T U_L = s U_0` for one positive singular value `s` in `{s_1,...,s_r}` of `M` (so the columns of `U_0,U_L` are matching right/left singular vectors of `M` for this `s`; the value 0 is excluded), `J_p=s`, and `Sigma` is an arbitrary diagonal matrix with positive entries and `||Sigma||_p=1`.

**C2 (threshold p=L).** `sup J_p = s_1` for `p<=L` and `= J_p^max` for `p>L`. The maximising part of `K` is asymptotically stable for the direction `W/t`; every other element of `K` has, in each of its neighbourhoods, points with strictly larger `J_p`; no early-flow solution from such a point converges in direction to that element. For `p>L` the maximisers have rank `r`, and along every early-flow solution whose direction `W(t)/t` approaches the maximising part of `K` (equivalently, along which `J_p` tends to `J_p^max`), `P/||P||_F -> U diag(s_i^{L/(p-L)})V^T/norm`. For `p<L` the maximisers in `K` have rank one: `k=1`, `Sigma=(1)`, the single columns of `U_0,U_L` are a matching pair of right/left singular vectors of `M` for the singular value `s_1`, and `J_p=s_1`. Here `s_1` is the singular value of `M` that the pair uses; the only positive singular value of each layer and of the product is 1. The same holds for `p=L` if `s_1` is a simple singular value of `M`, that is, if `r=1`, or if `r>=2` and `s_1>s_2`.

**C3 (almost every start).** If `p>L` and (`r=1` or `L=2`), for almost every start every early-flow solution has the full-rank limit of C2.

**C4 (mode order on special solutions).** Parts (i), (ii) concern the aligned balanced solution from `eps*Wbar`, where `Wbar` is an aligned balanced start and `eps>0` is sufficiently small; (iii) concerns diagonal starts and solutions that stay diagonal; (iv) concerns one rank-one family and asserts existence of a solution. On an aligned balanced solution write `P=U diag(s_1c_1^L,...,s_rc_r^L)V^T`, `c_i>=0`; mode `i` completes when `c_i=1`. Let `kappa=(2L-p)/(L(p-1))`.
 (i) `p>L`: there is an increasing clock `S(t)` with `K_p(c_i) = s_i^kappa S + o(1)` as `eps->0+` until mode `i` completes, `K_p(c)=int_0^c (x^{L-1}(1-x^L))^{-1/(p-1)}dx`, and `K_p(1)<infty`. Hence, in the limit, modes with distinct `s_i` complete at finite times, which are distinct if `p != 2L`: larger first for `L<p<2L`, smaller first for `p>2L`. At `p=2L` all modes complete together in the limit.
 (ii) `1<p<L`: if `tau_i = s_i^{-1/(p-1)}w_i^{-(L-p)/(p-1)}` has a unique minimiser `j`, then for each `0<theta<1`, when `c_j=theta` all other `c_i` are `o(1)` as `eps->0+`. For `p=L`, if `s_1` is a simple singular value of `M` (`r=1`, or `r>=2` and `s_1>s_2`), the same holds, again for each `0<theta<1`, with `j=1` for all `w`. If `r=1`, there are no other `c_i`, and the claim about them is empty.
 (iii) `1<p<L`: for every `j` there is a nonempty open set of diagonal starts `Wbar_l=Q_l diag(w_{l,i})Q_{l-1}^T` (not nec. balanced) such that some early-flow solution stays diagonal, and along every early-flow solution that stays diagonal the direction converges to the rank-one direction of mode `j`; in the full matrix space that direction is not stable if `s_j<s_1`.
 (iv) Let `r>=2`, `s_1>s_2` and `1<p<infty`. Consider `W_1=e_1(xi v_2+eta v_1)^T`, `W_L=(xi u_2+eta u_1)e_{L-1}^T`, `W_l=beta e_le_{l-1}^T` for `1<l<L`, with unit vectors `e_l` and `xi,eta,beta>0` (`u_i,v_i` the columns of `U,V`). From each such start there is an early-flow solution that keeps this form, and on it `eta = C xi^{s_1/s_2}` with `C` constant; with `a=s_1/s_2`, the tangent `eta/xi` of the angle to mode 2 satisfies `C(xi(0)+t/(1+a^2lam^2)^{1/2})^{a-1} <= eta(t)/xi(t) <= C(xi(0)+t)^{a-1}` for every `lam>0` and every `t>=0` with `eta(t)/xi(t)<=lam`; so while the angle is small it grows like `(xi(0)+t)^{a-1}`, and for `t>=xi(0)` like `t^{a-1}`. For `p>L` and `r>=3` it is not the only one: on the solution above `rank P(t)=1`, while another early-flow solution from the same start has `rank P(t)=2` for all `t>0`.

## Not proved here

For `L>=3` and `r>=2` it is **not** proved that `B_{2L}` (or `B_p`, `L<p<infty`) has full measure. By C1 the only possible obstruction is a positive-measure set of starts whose early direction approaches partial-rank elements of `K` (`|I|<r`). In numerical runs of the early flow for `L=3`, `J_p/J_p^max` exceeded `0.99` for every sampled random start at the final time `t=1.015^600-1` (`log(1+t)` about `8.93`); equality at a finite time was not tested. These runs are evidence only and do not settle this. The rate `eps^{L/(2L-1)}` for starts that are not aligned balanced is not claimed either.

## Prior work

The emergence threshold `p=L` and the order flip at `p=2L` for spectrally aligned, layer-balanced starts are due to Moshtaghifar, Garrod, Schmidt and Thrampoulidis (*Power Steepest Mirror Flow*, OPT 2026); C4(i) is included for completeness and is not claimed as new. On that family, for starts with `w_i^L/s_i` constant, their result at `p=2L` also keeps `P(t)` proportional to `M`, so straight-line optimality there is a corollary of their work; the content of Theorem B is the convergence without alignment or balance, and the rate for unequal `w_i^L/s_i`. Related: Kang et al. (arXiv:2602.06385; operator norm and two factors, from small starts that need not be aligned), Dragutinovic, Zhang and Ranganath (arXiv:2603.00742), Bernstein and Newhouse (arXiv:2409.20325).
