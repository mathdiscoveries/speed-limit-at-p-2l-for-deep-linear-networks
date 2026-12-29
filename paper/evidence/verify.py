#!/usr/bin/env python3
"""Self-contained checks for target.md / proof.md (numpy, scipy, sympy; no data files, no network).

Labels:  [EXACT] symbolic identity.   [NUM] floating-point test of an identity, inequality or limit.
The numerical checks are evidence that the statements were transcribed correctly.  They are NOT a proof;
the proofs are in proof.md and do not depend on this script.

Covered (statement -> check)
  easy half, Lemma 1        Horn-Hoelder bound, cyclic identity, gradient inequality on random weights
  Theorem A                 p != 2L: random full-matrix starts and a grid of aligned balanced starts, delta = 0.01;
                            p = 2L and equal singular values: the attaining solution in full weight space, all h_l > r;
                            p = infinity: the exhibited path is a selection of the inclusion and arrives on time
  B1, B2                    certificate and sup error for 2x2 layers, L = 2,3, both orientations; the J-threshold of B2
  B4                        exact aligned solution over all times (incomplete beta function), both rate cases;
                            integration in the full weight space with all h_l > r, both rate cases;
                            estimates (a) and (b) of the uniqueness lemma
  C1, C2                    listed elements of K solve V = Phi(G(V)); values of J; instability directions;
                            diagnostic only: spectrum of Db, b(V) = Phi(G(V)), and of the direction flow, Db - I
  B3, C3                    random starts of the early flow (L = 2 and L = 3); inequality (5.3); pair monotonicity
  C4                        (i) completion times c_i = 1 from (8.1) with the exact clock end points, and their limits;
                            cross-check of the clock against time integration at the 99% event c_i^L = 0.99, (ii) aligned balanced solution up to the event c_j = theta, across eps,
                            for p < L and p = L; early-flow proxy for the winner, (iii) the two inequalities of proof.md, Section 9,
                            that make the region invariant for the delta used; diagonal starts from O_j run to log(1+t) = 30;
                            two larger delta for which the region is not invariant, (iv) rotation law and,
                            for p > L, approximations of the second solution by small positive seeds
Starts: every start Wbar used below, for the flow (from eps Wbar) or the early flow (from Wbar), satisfies ||Wbar_l||_p <= 1.
Each group records the norms of its starts with start() and fails if one exceeds 1 by more than 1e-12 (rounding).  Random
draws are scaled to norm 1 in every layer, or divided by one common factor R >= max(1, max_l ||X_l||_p); the starts for the
invariant region of C4(iii) are drawn from the open set O_j of proof.md by rejection and are not rescaled.
Not tested: completeness of the list K in C1 (rests on Lemma 4), measure-zero statements as such, and the limits
eps -> 0, delta -> 0 themselves (only small values are sampled).  The L = 3 random-start runs concern a statement
that is not proved here for r >= 2; they do not support any claimed theorem.
Independent groups run in parallel processes when possible.  Exit code 0 iff every check passes.
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"): os.environ.setdefault(_v, "1")
import sys, time, traceback
import numpy as np

tr = lambda X: np.swapaxes(X, -1, -2)
ip = lambda X, Y: (X * Y).sum((-1, -2))
fro = lambda X: np.sqrt(ip(X, X))

def phi(G, p):
    """Schatten-p steepest direction (batched); returns 0 where G = 0 (an admissible selection)."""
    U, s, V = np.linalg.svd(G, full_matrices=False)
    m = s.max(-1, keepdims=True)
    t = (s / np.where(m > 0, m, 1)) ** (1 / (p - 1))
    t = t / np.maximum((t ** p).sum(-1, keepdims=True) ** (1 / p), 1e-300)
    return (U * t[..., None, :]) @ V

def sn(X, p):
    s = np.linalg.svd(X, compute_uv=False)
    return s.max(-1) if p == np.inf else (s ** p).sum(-1) ** (1 / p)

STARTS = []          # largest layer norm of every start used by the current group
def start(W, p):
    """record max_l ||W_l||_p for a start (or a batch of starts) W = Wbar and return W unchanged"""
    STARTS.append(np.ravel(np.max([sn(w, p) for w in W], 0))); return W

def into_ball(X, p):
    """X / R with one factor R = max(1, max_l ||X_l||_p) for all layers of a tuple (batched)"""
    R = np.maximum(1, np.max([sn(x, p) for x in X], 0)); return [x / R[..., None, None] for x in X]

def prod(W):
    P = W[0]
    for w in W[1:]: P = w @ P
    return P

def grads(W, E):
    L = len(W); out = []
    for l in range(L):
        G = E
        if l < L - 1: G = tr(prod(W[l + 1:])) @ G
        if l > 0: G = G @ tr(prod(W[:l]))
        out.append(G)
    return out

def J(W, M, p): return ip(M, prod(W)) / np.prod([sn(w, p) for w in W], 0)
def frame(rng, h, r): return np.linalg.qr(rng.normal(size=(h, r)))[0]
def Jmax(s, p, L): return (np.asarray(s, float) ** (p / (p - L))).sum() ** ((p - L) / p)

def flow(W, M, px, eps, Tend, c=.02, dmax=2e-3, rec=None, tfine=np.inf, dfine=2.5e-4):
    """Midpoint rule for the flow.  After t = tfine the step is dfine: once P is near M the unit-speed field
    overshoots by O(step), a time-discretisation floor that shrinks linearly with the step."""
    t = 0.
    while t < Tend:
        if rec is not None and rec(t, W): return W
        dt = min(c * (eps + t), dmax if t < tfine else dfine, Tend - t + 1e-15)
        k = [phi(g, px) for g in grads(W, M - prod(W))]
        W2 = [w + dt / 2 * x for w, x in zip(W, k)]
        k = [phi(g, px) for g in grads(W2, M - prod(W2))]
        W = [w + dt * x for w, x in zip(W, k)]; t += dt
    if rec is not None: rec(t, W)
    return W

def early(W, M, px, tau, d=.01, rec=None):
    """Early flow up to log(1+t) ~ tau."""
    t = 0.
    for _ in range(int(tau / d)):
        dt = d * (1 + t)
        k = [phi(g, px) for g in grads([w + dt / 2 * x for w, x in zip(W, [phi(g, px) for g in grads(W, M)])], M)]
        W = [w + dt * x for w, x in zip(W, k)]; t += dt
        if rec is not None: rec(t, W)
    return W

def rfield(u, s, Lx, px):
    """aligned balanced vector field for u"""
    g = (s - u ** Lx) * u ** (Lx - 1)
    return np.sign(g) * np.abs(g) ** (1 / (px - 1)) / max((np.abs(g) ** (px / (px - 1))).sum() ** (1 / px), 1e-300)

# ================================================================= groups
def g_exact(check, rng):
    import sympy as sp
    p, L = sp.symbols('p L', positive=True)
    sol = sp.solve(sp.Eq(1 / L, (2 * L - 1) / (L * (p - 1))), p)
    check("[EXACT] A: 1/L = (2L-1)/(L(p-1)) iff p = 2L", [sp.simplify(x - 2 * L) for x in sol] == [0])
    kap = (2 * L - 1) / (L * (p - 1)) - 1 / L
    check("[EXACT] C: rate exponent equals (2L-p)/(L(p-1))", sp.simplify(kap - (2 * L - p) / (L * (p - 1))) == 0)
    alpha = (L - 1) / (p - 1)
    check("[EXACT] B: 1-alpha = L/(2L-1) at p=2L", sp.simplify((1 - alpha).subs(p, 2 * L) - L / (2 * L - 1)) == 0)
    check("[EXACT] C: (1/(p-1))/(1-alpha) = 1/(p-L)", sp.simplify((1 / (p - 1)) / (1 - alpha) - 1 / (p - L)) == 0)
    check("[EXACT] C: exponent of s_i in tau_i is -1/(p-1)", sp.simplify(-kap + (alpha - 1) / L + 1 / (p - 1)) == 0)
    H, n, rho, rd = sp.symbols('H n rho rd', positive=True)
    expr = ((H - n / 2) * rd / rho) / rho - H * rd / rho ** 2 + rd / 2
    check("[EXACT] B1: certificate derivative identity", sp.simplify(expr - rd / 2 * (1 - n / rho ** 2)) == 0)
    m, j = sp.symbols('m j', positive=True)
    e2 = n - 2 * rho / m * (rho * j - rho ** 2 / 2 + n / 2) + rho ** 2 - (1 - rho / m) * (n - rho ** 2) - 2 * rho ** 2 * (1 - j / m)
    check("[EXACT] B1: distance identity", sp.simplify(e2) == 0)

def g_static(check, rng):
    worst = worst2 = idn = 0
    for Lx in (2, 3, 4, 5):
        for px in (1.3, 2.0, Lx, 2 * Lx, 11.0):
            dims = [4] + [int(rng.integers(3, 6)) for _ in range(Lx - 1)] + [5]
            W = [rng.normal(size=(200, dims[i + 1], dims[i])) for i in range(Lx)]
            worst = max(worst, (sn(prod(W), px / Lx) / np.prod([sn(w, px) for w in W], 0)).max())
        r = 3; s = np.array([2., 1., .4]); M = (frame(rng, 5, r) * s) @ frame(rng, 4, r).T
        W[0][:100] *= .1; W[-1][:50] *= 3
        G = grads(W, M); f = ip(M, prod(W))
        rhs = r ** (Lx - 2) / s[-1] * np.prod([fro(g) for g in G], 0)
        worst2 = max(worst2, (np.abs(f) ** (Lx - 1) / rhs).max())
        N = M.T @ prod(W); lhs = np.linalg.matrix_power(N, Lx - 1) @ M.T
        R = tr(G[0])
        for g in G[1:]: R = R @ tr(g)
        idn = max(idn, (fro(lhs - R) / fro(lhs)).max())
    check("[NUM] (0.1): ||W_L..W_1||_{p/L} <= prod ||W_l||_p", worst <= 1 + 1e-10, f"max ratio {worst:.4f}")
    check("[NUM] Lemma 1: cyclic identity (M^T P)^(L-1) M^T = G_1^T...G_L^T", idn < 1e-8, f"rel err {idn:.1e}")
    check("[NUM] Lemma 1: |<M,P>|^(L-1) <= r^(L-2)/s_r prod ||G_l||_F", worst2 <= 1 + 1e-10, f"max ratio {worst2:.4f}")

    bad = badJ = 0; dirs = []
    s = np.array([2.0, 1.3, .7]); h = 4; M = np.diag(s)
    for Lx, px in ((2, 4), (3, 6), (3, 4), (3, 9), (3, 2), (4, 3), (2, 1.5)):
        for I in ([0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]):
            sg = np.zeros(3); sg[I] = s[I] ** (1 / (px - Lx)); sg /= (sg[I] ** px).sum() ** (1 / px)
            Q = [np.eye(3)] + [frame(rng, h, 3) for _ in range(Lx - 1)] + [np.eye(3)]
            W = [(Q[i + 1] * sg) @ Q[i].T for i in range(Lx)]
            def phir(G, k):   # exact-rank version: discard rounding-level singular values
                U, t, Vt = np.linalg.svd(G, full_matrices=False); t = np.where(np.arange(t.size) < k, t, 0) ** (1 / (px - 1))
                return (U * (t / (t ** px).sum() ** (1 / px))) @ Vt
            bad = max(bad, max(fro(phir(g, len(I)) - w) for g, w in zip(grads(W, M), W)))
            JI = (s[I] ** (px / (px - Lx))).sum() ** ((px - Lx) / px); badJ = max(badJ, abs(ip(M, prod(W)) / JI - 1))
            # C2 instability directions at the non-maximal elements
            for dl in (.2, .05, .01):
                if px > Lx and len(I) < 3:
                    j = [i for i in range(3) if i not in I][0]; sg2 = sg.copy(); sg2[j] = dl
                    X = [(Q[i + 1] * sg2) @ Q[i].T for i in range(Lx)]
                    want = (JI + s[j] * dl ** Lx) / (1 + dl ** px) ** (Lx / px)
                elif px < Lx and len(I) >= 2:
                    mm = np.where(sg > 0, sg, 0) ** px; sh = dl * mm[I].min(); mm[I[0]] += sh; mm[I[1]] -= sh
                    X = [(Q[i + 1] * mm ** (1 / px)) @ Q[i].T for i in range(Lx)]; want = (s * mm ** (Lx / px)).sum()
                elif px < Lx and I != [0]:
                    v = np.zeros(3); v[I[0]] = np.cos(dl); v[0] = np.sin(dl)
                    X = [w.copy() for w in W]; q1 = Q[1][:, I[0]]; qL = Q[Lx - 1][:, I[0]]
                    X[0] = np.outer(q1, v); X[-1] = np.outer(v, qL); want = JI + (s[0] - s[I[0]]) * np.sin(dl) ** 2
                else: continue
                dirs.append((J(X, M, px) - JI, abs(J(X, M, px) - want)))
    dirs = np.array(dirs)
    check("[NUM] C1: listed elements of K solve V=Phi(G(V)) (completeness of the list is not tested)", bad < 1e-9, f"{bad:.1e}")
    check("[NUM] C1: value J_I = (sum_I s_i^{p/(p-L)})^{(p-L)/p}", badJ < 1e-9, f"{badJ:.1e}")
    check("[NUM] C2: J_p is strictly larger along every instability direction, p != L", dirs[:, 0].min() > 1e-13 and dirs[:, 1].max() < 1e-12,
          f"{len(dirs)} cases, min gain {dirs[:,0].min():.1e}, formula err {dirs[:,1].max():.1e}")
    # p = L: rotation inside a rank-2 element with equal singular values s = 1 < s_1 = 2
    gain = 9; se = np.array([2., 1., 1.])
    for Lx in (2, 3, 4):
        sg = np.array([.8, .5]); sg /= (sg ** Lx).sum() ** (1 / Lx); Q = [frame(rng, h, 2) for _ in range(Lx - 1)]
        for th in (.2, .05, .01):
            Y = np.array([[np.sin(th), 0], [np.cos(th), 0], [0, 1.]]); Qs = [Y] + Q + [Y]
            X = [(Qs[i + 1] * sg) @ Qs[i].T for i in range(Lx)]
            g = J(X, np.diag(se), Lx) - 1; gain = min(gain, g if abs(g - sg[0] ** Lx * np.sin(th) ** 2) < 1e-12 else -1)
    check("[NUM] C2: same for p = L (rotation towards mode 1)", gain > 0, f"min gain {gain:.1e}")

    # linearisation at the full direction (diagnostic for the exponent L/(2L-1)).  spec returns the eigenvalues of Db for
    # b(V) = Phi(G^0(V)); the direction flow in tau = log(1+t) is dV/dtau = b(V) - V, so its eigenvalues are those of Db minus 1
    def spec(Lx, px, s):
        s = np.array(s, float); r = len(s); sg = s ** (1 / (px - Lx)); sg /= (sg ** px).sum() ** (1 / px)
        M = np.diag(s); m = Lx * r * r; v0 = np.concatenate([np.diag(sg).ravel()] * Lx); e = 1e-6; D = np.eye(m) * e
        F = lambda X: np.concatenate([phi(g, px).reshape(m, -1) for g in grads([X[:, i * r * r:(i + 1) * r * r].reshape(m, r, r) for i in range(Lx)], M)], 1)
        return np.sort(np.linalg.eigvals(((F(v0 + D) - F(v0 - D)) / (2 * e)).T).real)[::-1]
    ok = True
    for Lx in (2, 3, 4):
        for s_ in ([1, 1], [2, .5], [2, 1.8]):
            ev = spec(Lx, 2 * Lx, s_); ok &= np.allclose(ev[:Lx - 1], 1, atol=1e-5) and abs(ev[Lx - 1] - (Lx - 1) / (2 * Lx - 1)) < 1e-5
    check("[NUM] B: diagnostic, Db has L-1 gauge eigenvalues 1, next (L-1)/(2L-1); direction flow Db-I: 0 and -L/(2L-1)", ok)

    # divergence-free: G_l does not involve W_l
    Lx, px = 3, 6; M = np.diag([2., .7]); W = [rng.normal(size=(2, 2)) for _ in range(3)]; dv = 0; e = 1e-5
    for l in range(3):
        for i in range(2):
            for j in range(2):
                a = [w.copy() for w in W]; a[l][i, j] += e; b = [w.copy() for w in W]; b[l][i, j] -= e
                dv += (phi(grads(a, M)[l], px) - phi(grads(b, M)[l], px))[i, j] / (2 * e)
    check("[NUM] (4.1): early flow is divergence free", abs(dv) < 1e-8, f"{dv:.1e}")

def g_53(check, rng):
    """(5.3): <D, grad nu(v) - grad nu(v*)> >= c0 e^{q-2} |P_c D|^2 - C |D|^2, with one c0 and one C for all e."""
    s = np.array([2., 1., .5]); S = np.sqrt(s); h = 4; n = 4000
    for px in (3., 4., 8.):
        q = px / (px - 1); worst = np.inf; raw = []
        for I in ([0], [1], [2], [0, 1], [0, 2], [1, 2]):
            k = len(I); sg = s[I] ** (1 / (px - 2)); sg /= (sg ** px).sum() ** (1 / px); Y = np.eye(3)[:, I]
            c = (frame(rng, h, k) * sg) @ Y.T * S; cp = np.linalg.pinv(c); Pl = np.eye(h) - c @ cp; Pr = np.eye(3) - cp @ c
            gn = lambda v: phi(v * S, px) * S
            for e in (1e-1, 1e-2, 1e-3, 1e-4, 1e-5):
                X = rng.normal(size=(n, h, 3)); X *= (2 * e * rng.uniform(size=n) / fro(X))[:, None, None]
                D = rng.normal(size=(n, h, 3)); D[: n // 2] = Pl @ D[: n // 2] @ Pr        # half of the pairs differ inside ran P_c
                D *= (e * 10 ** rng.uniform(-3, 0, size=n) / fro(D))[:, None, None]
                v, w = c + X / 2 + D / 2, c + X / 2 - D / 2
                lhs = ip(D, gn(v) - gn(w)); PD = fro(Pl @ D @ Pr) ** 2; DD = fro(D) ** 2
                worst = min(worst, ((lhs + 50 * DD - .02 * e ** (q - 2) * PD) / DD).min())
                raw.append((e, (lhs / PD)[: n // 2].min() * e ** (2 - q)))
        lo = [min(x for ee, x in raw if ee == e) for e in (1e-1, 1e-3, 1e-5)]
        check(f"[NUM] (5.3) with c0=0.02, C=50, p={px:g}, e=1e-1..1e-5", worst >= 0,
              f"min slack/|D|^2 {worst:.2f}; min <D,Dgrad>/(e^(q-2)|D|^2) inside ran P_c at e=1e-1,1e-3,1e-5: " + ", ".join(f"{x:.2f}" for x in lo))

def g_cert(check, rng, Lx):
    for s in ([1., 1.], [2., .5]):
        px = 2 * Lx; M = np.diag(s); nM = np.linalg.norm(M); B = 24; Ts = nM ** (1 / Lx)
        W0 = [rng.normal(size=(B, 2, 2)) for _ in range(Lx)]; W0 = [w / sn(w, px)[:, None, None] for w in W0]
        o = np.linalg.det(prod(W0)); W0[0][:, 0] *= np.where((o < 0) == (np.arange(B) < B // 2), 1, -1)[:, None]
        o = np.linalg.det(prod(W0)); med = []; start(W0, px)
        for eps in (1e-2, 1e-3, 1e-4):
            st = dict(err=np.zeros(B), cert=-9., mono=9., t0=None)
            def rec(t, W):
                P = prod(W); st['err'] = np.maximum(st['err'], fro(P - min(1, t ** Lx / nM) * M))
                if st['t0'] is None and t >= .05:
                    st['t0'] = t; st['w'] = [sn(w, px) for w in W]
                    st['J'] = ip(M, P) / np.prod(st['w'], 0); st['psi'] = None
                if st['t0'] is not None:
                    rh = np.prod([t - st['t0'] + w for w in st['w']], 0); live = rh <= nM * (1 - 1e-3)
                    psi = (ip(M, P) - ip(P, P) / 2) / rh + rh / 2
                    if st['psi'] is not None and live.any(): st['mono'] = min(st['mono'], (psi - st['psi'])[live].min())
                    st['psi'] = psi
                    gap = ip(P - rh[:, None, None] * M / nM, P - rh[:, None, None] * M / nM) - 2 * rh ** 2 * (1 - st['J'] / nM)
                    if live.any(): st['cert'] = max(st['cert'], gap[live].max())
            flow([eps * w for w in W0], M, px, eps, 1.05 * Ts, rec=rec, dmax=4e-3, tfine=Ts - .02)
            med.append((st['err'][o < 0].max(), st['err'][o > 0].max()))
            check(f"[NUM] B1: certificate L={Lx} s={s} eps={eps}", st['cert'] < 2e-3 and st['mono'] > -2e-3,
                  f"max excess {st['cert']:.1e}, min increment {st['mono']:.1e}")
        check(f"[NUM] B: sup error decreases with eps, wrong/right orientation, L={Lx} s={s}",
              med[-1][0] < .2 * med[0][0] and med[-1][1] < .2 * med[0][1] and max(med[-1]) < .05 * nM,
              "worst (wrong,right) " + " ".join(f"({a:.4f},{b:.4f})" for a, b in med))
def g_cert2(check, rng): g_cert(check, rng, 2)
def g_cert3(check, rng): g_cert(check, rng, 3)

def aligned_exact(z, s, Lx, eps, n=700):
    """The aligned balanced solution at p = 2L: k(c_i) = k(eps z_i) + S, k(c) = B(c^L; a, 1-a)/L, a = 1/(2L-1),
    t = int N dS.  Returns (t, c) on a grid that ends when the last mode completes.  The grid in S is graded towards
    S = 0 and towards the completion value of every mode, where N is not smooth; 5-point Gauss rule per panel."""
    from scipy.special import betainc, betaincinv, beta
    a = 1 / (2 * Lx - 1); K1 = beta(a, 1 - a) / Lx; k0 = K1 * betainc(a, 1 - a, (eps * z) ** Lx); Sj = K1 - k0; Smax = Sj.max()
    gr = Smax * 10. ** np.linspace(-14, 0, n); S = np.concatenate([[0], gr] + [x for q in Sj for x in ([q], q - gr, q + gr)])
    S = np.unique(S[(S >= 0) & (S <= Smax)])
    cpow = lambda S: betaincinv(a, 1 - a, np.minimum((k0 + S[:, None]) / K1, 1))
    xg, wg = np.polynomial.legendre.leggauss(5); h = np.diff(S); X = (S[:-1, None] + h[:, None] * (xg + 1) / 2).ravel()
    cL = cpow(X); rest = betaincinv(1 - a, a, np.maximum(Sj - X[:, None], 0) / K1)          # 1 - c^L without cancellation
    g = (cL ** ((Lx - 1) / Lx) * rest) ** a; N = ((s ** 2 * g ** (2 * Lx)).sum(1) ** (1 / (2 * Lx))).reshape(-1, 5)
    return np.concatenate([[0], np.cumsum((N * wg).sum(1) * h / 2)]), cpow(S) ** (1 / Lx)

def g_b4_exact(check, rng):
    s = np.array([2., 1., .5]); m = np.linalg.norm(s)
    for Lx in (2, 3, 4):
        for z, tgt, nm in ((np.array([.6, .3, .5]), 2 ** (Lx / (2 * Lx - 1)), "z not constant: 2^(L/(2L-1))"), (np.full(3, .4), 2., "z constant: 2")):
            E = []; mb = 0; sp = 0; start([np.diag(z * s ** (1 / Lx))] * Lx, 2 * Lx)
            for eps in (4e-6, 2e-6, 1e-6):
                t, c = aligned_exact(z, s, Lx, eps)
                E.append(np.linalg.norm(s * (c ** Lx - np.minimum(1, t[:, None] ** Lx / m)), axis=1).max())
                u = s ** (1 / Lx) * c; mb = max(mb, ((u ** (2 * Lx)).sum(1) ** (1 / (2 * Lx)) - eps * ((s ** (1 / Lx) * z) ** (2 * Lx)).sum() ** (1 / (2 * Lx)) - t).max())
            r1, r2 = E[0] / E[1], E[1] / E[2]
            check(f"[NUM] B4: aligned solution over all times, L={Lx}, {nm}", abs(r1 / tgt - 1) < .02 and abs(r2 / tgt - 1) < .02 and mb < 1e-6,
                  f"halving ratios {r1:.4f} {r2:.4f} target {tgt:.4f}; err(1e-6)={E[2]:.2e}")

def g_b4_full(check, rng):
    """Full weight space, all h_l > r.  SVD rounding feeds the complement blocks (size printed); P is compared with the exact aligned solution."""
    from scipy.interpolate import PchipInterpolator as Pchip
    s = np.array([2., .5]); m = np.linalg.norm(s); r = 2
    for Lx, dims in ((2, (3, 4, 3)), (3, (3, 4, 4, 3))):
        Q = [frame(rng, h, r) for h in dims]; M = (Q[-1] * s) @ Q[0].T; Ts = m ** (1 / Lx)
        for z, tgt, nm in ((np.array([.6, .2625]), 2 ** (Lx / (2 * Lx - 1)), "z not constant"), (np.array([.5, .5]), 2., "z constant")):
            E = []; dev = comp = 0
            for eps in (4e-6, 2e-6, 1e-6):
                te, ce = aligned_exact(z, s, Lx, eps); st = [0., 0., 0.]; kp = np.concatenate([[True], np.diff(te) > 1e-13]); ref = Pchip(te[kp], ce[kp])
                def rec(t, W):
                    P = prod(W); st[0] = max(st[0], fro(P - min(1, t ** Lx / m) * M))
                    c = ref(t); st[1] = max(st[1], fro(P - (Q[-1] * (s * c ** Lx)) @ Q[0].T))
                    st[2] = max(st[2], max(fro(W[l] - Q[l + 1] @ (Q[l + 1].T @ W[l] @ Q[l]) @ Q[l].T) for l in range(Lx)))
                w = start([(Q[l + 1] * (z * s ** (1 / Lx))) @ Q[l].T for l in range(Lx)], 2 * Lx)
                flow([eps * x for x in w], M, 2 * Lx, eps, .97 * Ts, c=.01, rec=rec)
                E.append(st[0]); dev = max(dev, st[1]); comp = max(comp, st[2])
            r1, r2 = E[0] / E[1], E[1] / E[2]
            check(f"[NUM] B4: full weight space h={dims}, r=2, {nm}, t<=0.97T*", abs(r1 / tgt - 1) < .05 and abs(r2 / tgt - 1) < .05 and dev < .05 * E[2],
                  f"halving ratios {r1:.3f} {r2:.3f} target {tgt:.3f}; |P-aligned| {dev:.1e}; blocks outside ran Q_l {comp:.1e}")

def g_lemma(check, rng):
    """Uniqueness lemma for p = 2L, all h_l > r: (a) off-diagonal blocks of Phi are O(|x|); (b) complement block grows at most linearly."""
    s = np.array([2., .5]); r = 2
    for Lx, dims in ((2, (4, 5, 4)), (3, (4, 5, 4, 5))):
        px = 2 * Lx; hL, h0 = dims[-1], dims[0]; M = np.zeros((hL, h0)); M[:2, :2] = np.diag(s); B = 400; R = []
        for zeta in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
            u = s ** (1 / Lx) * rng.uniform(.1, .9, size=(B, 1)) * rng.uniform(.9, 1.1, size=(B, 2)); W = []
            for l in range(Lx):
                a, b = dims[l + 1], dims[l]; X = rng.normal(size=(B, a, b)); K = np.zeros((a, b)); K[:2, :2] = K[2:, 2:] = 1
                w = X * (.01 * K + zeta * (1 - K)) * u.min(1)[:, None, None]; w[:, 0, 0] += u[:, 0]; w[:, 1, 1] += u[:, 1]; W.append(w)
            off = lambda A: np.sqrt((A[:, :2, 2:] ** 2).sum((1, 2)) + (A[:, 2:, :2] ** 2).sum((1, 2)))
            x = np.sqrt(sum(off(w) ** 2 for w in W)); R.append(max((off(phi(g, px)) / x * u.min(1)).max() for g in grads(W, M - prod(W))))
        check(f"[NUM] B4 lemma (a): |off-diagonal of Phi(G_l)| <= C|x|, L={Lx}, h={dims}", max(R) < 5 * min(R),
              "max ratio for |x|~1e-2..1e-6: " + " ".join(f"{x:.2f}" for x in R))
        # (b) block-diagonal system; blocks are kept separate so rounding cannot mix them
        def fld(A, E):
            G1 = grads(A, np.diag(s) - prod(A)); G2 = grads(E, -prod(E)); o1 = []; o2 = []
            for g1, g2 in zip(G1, G2):
                U1, a1, V1 = np.linalg.svd(g1, full_matrices=False); U2, a2, V2 = np.linalg.svd(g2, full_matrices=False)
                a1 = a1 ** (1 / (px - 1)); a2 = a2 ** (1 / (px - 1)); n = ((a1 ** px).sum() + (a2 ** px).sum()) ** (1 / px)
                o1.append((U1 * a1 / n) @ V1); o2.append((U2 * a2 / n) @ V2)
            return o1, o2
        eps = 1e-2; z = np.array([.6, .2625]) * s ** (1 / Lx); E0 = into_ball([rng.normal(size=(dims[l + 1] - 2, dims[l] - 2)) for l in range(Lx)], px); gr = []; dv = []
        ref = None
        for kap in (0., 1e-2, 1e-4, 1e-6, 1e-8):
            start([np.block([[np.diag(z), np.zeros((2, x.shape[1]))], [np.zeros((x.shape[0], 2)), kap * x]]) for x in E0], px)
            A = [eps * np.diag(z) for _ in range(Lx)]; E = [eps * kap * x for x in E0]; t = 0; mx = 0; tr_ = []
            while t < .9 * np.linalg.norm(s) ** (1 / Lx):
                dt = min(.03 * (eps + t), 5e-3); f1, f2 = fld(A, E)
                f1, f2 = fld([a + dt / 2 * f for a, f in zip(A, f1)], [a + dt / 2 * f for a, f in zip(E, f2)])
                A = [a + dt * f for a, f in zip(A, f1)]; E = [a + dt * f for a, f in zip(E, f2)]; t += dt
                mx = max(mx, max(np.linalg.norm(x) for x in E)); tr_.append(np.concatenate([a.ravel() for a in A]))
            tr_ = np.array(tr_)
            if ref is None: ref = tr_
            else: gr.append(mx / (eps * kap)); dv.append(np.abs(tr_ - ref).max())
        check(f"[NUM] B4 lemma (b): complement block of size k*eps stays O(k), L={Lx}", max(gr) < 3 * min(gr) and dv[-1] < 1e-6,
              "max|E|/(k eps) for k=1e-2..1e-8: " + " ".join(f"{x:.2f}" for x in gr) + "; change of r x r block: " + " ".join(f"{x:.0e}" for x in dv))

def hit(W, M, px, eps, Tst, delta=.01, Tcap=3., **kw):
    """first time ||M-P||_F <= delta ||M||_F for a batch"""
    T = np.full(W[0].shape[0], np.inf); nM = np.linalg.norm(M)
    def rec(t, W):
        T[(fro(M - prod(W)) <= delta * nM) & np.isinf(T)] = t
        return np.isfinite(T).all()
    flow(W, M, px, eps, Tcap * Tst, rec=rec, **kw); return T

def g_A(check, rng):
    delta = .01; eps = 1e-3
    # attaining solution in full weight space, all h_l > r: x = (eps+t)/T, hence T_eps(delta) = T(1-delta)^{1/L} - eps
    for Lx, px, s in ((2, 4., [2., .5]), (3, 6., [2., .5]), (3, 6., [2., 1., .5]), (2, 3., [1., 1.]), (3, 9., [1., 1.])):
        s = np.array(s); r = len(s); Q = [frame(rng, r + 1 + (l % 2), r) for l in range(Lx + 1)]; M = (Q[-1] * s) @ Q[0].T
        Tst = (s ** (px / Lx)).sum() ** (1 / px); W = [eps * w for w in start([((Q[l + 1] * s ** (1 / Lx)) @ Q[l].T)[None] / Tst for l in range(Lx)], px)]
        T = hit(W, M, px, eps, Tst, dmax=1e-3)[0]; want = Tst * (1 - delta) ** (1 / Lx) - eps
        check(f"[NUM] A: speed limit attained in full weight space, L={Lx} p={px:g} s={s.tolist()}", abs(T - want) < 3e-3, f"T_eps/T* = {T/Tst:.4f}, predicted {want/Tst:.4f}")
    # p != 2L: random full-matrix starts and aligned balanced starts are slower
    s = np.array([2., .5]); M = np.zeros((3, 3)); M[0, 0], M[1, 1] = s
    for Lx, px in ((2, 2.5), (2, 3), (2, 6), (3, 4), (3, 9)):
        Tst = (s ** (px / Lx)).sum() ** (1 / px); best = 9
        W = [rng.normal(size=(24, 3, 3)) for _ in range(Lx)]; W = [eps * w for w in start([w / sn(w, px)[:, None, None] for w in W], px)]
        T = hit(W, M, px, eps, Tst, Tcap=2., dmax=5e-3, c=.03) / Tst
        for th in np.linspace(.02, .98, 25):
            u = np.array([th, (1 - th ** px) ** (1 / px)]); start([np.diag(u)] * Lx, px); u = 1e-5 * u; t = 0
            while np.linalg.norm(s - u ** Lx) > delta * np.linalg.norm(s) and t < 3 * Tst:
                dt = min(.03 * (1e-5 + t), 2e-3); u = u + dt * rfield(u + dt / 2 * rfield(u, s, Lx, px), s, Lx, px); t += dt
            best = min(best, t / Tst)
        check(f"[NUM] A: sampled starts slower than T_p^*, L={Lx} p={px}", best > 1 and T.min() > 1, f"best aligned {best:.4f}, best of 24 random {T.min():.4f} (delta=0.01; the attaining rate would give {(1-delta)**(1/Lx):.4f})")
    # p = infinity: the exhibited path
    ok = True
    for Lx in (2, 3):
        s = np.array([2., 1., .5]); Q = [frame(rng, 4 + l % 2, 3) for l in range(Lx + 1)]; M = (Q[-1] * s) @ Q[0].T; e = 1e-3; top = s ** (1 / Lx); start([Q[l + 1] @ Q[l].T for l in range(Lx)], np.inf)
        for t in np.linspace(0, top[0] - e, 60)[:-1]:
            u = np.minimum(e + t, top); du = (e + t < top) * 1.
            W = [(Q[l + 1] * u) @ Q[l].T for l in range(Lx)]; D = [(Q[l + 1] * du) @ Q[l].T for l in range(Lx)]
            ok &= all(abs(ip(g, d) - np.linalg.svd(g, compute_uv=False).sum()) < 1e-10 and sn(d, np.inf) < 1 + 1e-10 for g, d in zip(grads(W, M - prod(W)), D))
        ok &= np.linalg.norm(prod([(Q[l + 1] * np.minimum(top[0], top)) @ Q[l].T for l in range(Lx)]) - M) < 1e-12
    check("[NUM] A: p=inf, the path u_i=min(eps+t,s_i^{1/L}) is a selection of the inclusion and reaches M at T*-eps", ok)

def g_basin(check, rng, cases, B2=False):
    for Lx, px, s in cases:
        d = len(s); M = np.diag(s); W = [rng.normal(size=(120, d, d)) for _ in range(Lx)]; W = start([w / sn(w, px)[:, None, None] for w in W], px)
        o = np.linalg.det(prod(W)); f0 = ip(M, prod(W)); T = np.where(f0 < 0, np.inf, 0.); st = dict(j=J(W, M, px), m=9.)
        def rec(t, W):
            f = ip(M, prod(W)); T[(f > 0) & np.isinf(T)] = t; j = J(W, M, px); ok = st['j'] > 0
            if ok.any(): st['m'] = min(st['m'], (j - st['j'])[ok].min())
            st['j'] = j
        early(W, M, px, 9, d=.015, rec=rec); j = st['j'] / Jmax(s, px, Lx)
        bound = (d ** (Lx - 2) / s[-1] * np.maximum(-f0, 0)) ** (1 / Lx)
        tag = "" if Lx == 2 else " (sampled evidence only; almost-every-start statement open for L=3, r>=2)"
        check(f"[NUM] early flow L={Lx} p={px} s={s}: J monotone up to its maximum, delay bound" + tag, j.min() > .99 and (T <= bound + .05).all() and st['m'] > -1e-3,
              f"min J/J* {j.min():.5f}; {(o < 0).sum()} of 120 wrong orientation")
def g_basin1(check, rng):
    g_basin(check, rng, ((2, 4, [2., .5]), (2, 3, [2., 1., .5]), (3, 6, [2., .5])))
    # pair monotonicity (5.2)
    M = np.diag([2., 1., .5]); st = dict(q=None, m=9.); W = [rng.normal(size=(40, 4, 3)), rng.normal(size=(40, 3, 4))]
    X = [np.concatenate([w, w + .5 * rng.normal(size=w.shape)]) for w in W]
    R = np.maximum(1, np.max([sn(x, 4) for x in X], 0).reshape(2, 40).max(0)); R = np.tile(R, 2)[:, None, None]      # one factor per pair
    X = start([x / R for x in X], 4)
    def rec(t, X):
        q = ip(M, (X[1][:40] - X[1][40:]) @ (X[0][:40] - X[0][40:]))
        if st['q'] is not None: st['m'] = min(st['m'], ((q - st['q']) / (1 + np.abs(q))).min())
        st['q'] = q
    early(X, M, 4, 6, rec=rec)
    check("[NUM] (5.2): <M,(W_2-W_2*)(W_1-W_1*)> nondecreasing for solution pairs", st['m'] > -1e-3, f"min rel increment {st['m']:.1e}")
def g_basin2(check, rng):
    g_basin(check, rng, ((3, 6, [1., 1.]), (3, 6, [2., 1., .5]), (3, 4.5, [2., 1.])))
    # B2 threshold: starts whose J_{2L} is only slightly above (||M||^2 - s_r^2)^{1/2}
    for Lx, s in ((2, [2., 1., .5]), (3, [2., 1.]), (3, [1.5, 1., .8])):
        s = np.array(s); r = len(s); px = 2 * Lx; M = np.diag(s); m = np.linalg.norm(s); J2 = np.sqrt(m ** 2 - s[-1] ** 2); h = r + 1
        Q = [np.eye(r)] + [frame(rng, h, r) for _ in range(Lx - 1)] + [np.eye(r)]; keep = []
        for _ in range(4000):                # best rank-(r-1) direction + small missing block + smaller noise in all entries
            sg = s ** (1 / Lx); sg[-1] = 0; sg /= (sg ** px).sum() ** (1 / px); sg[-1] = dl = rng.uniform(.1, .45)
            W = [(Q[l + 1] * sg) @ Q[l].T + dl ** 2 * rng.uniform(0, .3) * rng.normal(size=(Q[l + 1].shape[0], Q[l].shape[0])) for l in range(Lx)]
            W = into_ball(W, px)                 # J is unchanged
            if J2 * (1 + 1e-6) < J(W, M, px) < J2 + .1 * (m - J2): keep.append(W)
            if len(keep) == 40: break
        if len(keep) < 40: check(f"B2 sampler found only {len(keep)} starts, L={Lx}", False); continue
        W = start([np.stack([k[l] for k in keep]) for l in range(Lx)], px); j0 = J(W, M, px); j1 = J(early(W, M, px, 12, d=.02), M, px)
        check(f"[NUM] B2: starts just above the threshold J_2L > (|M|^2-s_r^2)^(1/2) reach J=|M|, L={Lx} s={s.tolist()}", (j1 > .995 * m).all(),
              f"40 starts, (J0-J2)/(|M|-J2) in [{((j0-J2)/(m-J2)).min():.1e},{((j0-J2)/(m-J2)).max():.1e}], final min J/|M| {j1.min()/m:.5f}")

def g_C4(check, rng):
    # (i) event times from the clock, (8.1): T = int_0^S N(c(S')) dS'.  With y = c^L, K_p(c) = B(y; a, b)/L, a = (p-L)/(L(p-1)), b = (p-2)/(p-1)
    from scipy.special import betainc, betaincinv, beta
    def clock(w, s, Lx, px, eps, lev=1., n=200):
        """times at which c_i^L = lev on the aligned balanced solution from eps w; lev = 1 is completion, eps = 0 the limit"""
        a = (px - Lx) / (Lx * (px - 1)); b = (px - 2) / (px - 1); q = px / (px - 1); K1 = beta(a, b) / Lx; r = s ** ((2 * Lx - px) / (Lx * (px - 1)))
        k0 = K1 * betainc(a, b, (eps * w) ** Lx / s); end = (K1 - k0) / r; S = (K1 * betainc(a, b, lev) - k0) / r
        x, g = np.polynomial.legendre.leggauss(n); cuts = np.unique(np.concatenate([[0], end, S])); T = [0.]
        for lo, hi in zip(cuts, cuts[1:]):
            X = (lo + hi) / 2 + (hi - lo) / 2 * x[:, None]
            y = betaincinv(a, b, np.minimum((k0 + r * X) / K1, 1)); rest = betaincinv(b, a, np.clip((end - X) * r / K1, 0, 1))      # rest = 1 - c^L
            T.append(T[-1] + (hi - lo) / 2 * (g * ((s ** ((2 * Lx - 1) / Lx) * y ** ((Lx - 1) / Lx) * rest) ** q).sum(1) ** (1 / px)).sum())
        return np.array(T)[np.searchsorted(cuts, S)]
    def ev99(w, s, Lx, px, eps):
        """first times with c_i^L > 0.99 by integrating (7.2) in time; a 99% event, not completion"""
        u = eps * w; t = 0; done = np.full(len(s), np.inf)
        while t < 6 and np.isinf(done).any():
            dt = min(.03 * (eps + t), 1e-3); u = u + dt * rfield(u + dt / 2 * rfield(u, s, Lx, px), s, Lx, px); t += dt
            done[(u ** Lx > .99 * s) & np.isinf(done)] = t
        return done
    s = np.array([2., 1.]); w = np.array([.5, .5])
    for Lx, px, sgn in ((3, 4.5, 1), (3, 6., 0), (3, 9., -1)):
        start([np.diag(w)] * Lx, px)
        T0 = clock(w, s, Lx, px, 0.); T = np.array([clock(w, s, Lx, px, e) for e in (1e-2, 1e-4, 1e-6)]); err = np.abs(T - T0).max(1); quad = np.abs(clock(w, s, Lx, px, 1e-6, n=100) - T[2]).max()
        order = lambda x: {1: x[0] < x[1] - .01, 0: abs(x[0] - x[1]) < 1e-3, -1: x[1] < x[0] - .01}[sgn]
        tie = sgn != 0 or np.abs(T0 - np.linalg.norm(s) ** (1 / Lx)).max() < 1e-5
        check(f"[NUM] C4(i): completion times c_i=1 from (8.1), order and limit as eps->0, L={Lx} p={px:g}", order(T0) and order(T[2]) and tie and err[0] > err[1] > err[2] and err[2] < 1e-3 and quad < 1e-5,
              f"limits: large {T0[0]:.4f}, small {T0[1]:.4f}; eps=1e-6: {T[2][0]:.4f}, {T[2][1]:.4f}; max deviation for eps=1e-2,1e-4,1e-6: " + " ".join(f"{x:.1e}" for x in err))
        a, b = ev99(w, s, Lx, px, 1e-6), clock(w, s, Lx, px, 1e-6, .99)
        check(f"[NUM] C4(i): 99% event c_i^L=0.99 (not completion), time integration agrees with the clock, L={Lx} p={px:g}", np.abs(a - b).max() < 3e-3, f"integration {a[0]:.4f}, {a[1]:.4f}; clock {b[0]:.4f}, {b[1]:.4f}")
    s = np.array([1.7430794626208712, 1.]); w = np.array([.1, .8]); start([np.diag(w)] * 3, 4.5); a, b, c = clock(w, s, 3, 4.5, 1e-2, .99), clock(w, s, 3, 4.5, 1e-2), clock(w, s, 3, 4.5, 0.)
    check("[NUM] C4(i): at fixed eps the 99% events and the completions can come in opposite orders, L=3 p=4.5 eps=0.01", a[1] < a[0] - 1e-4 and b[0] < b[1] - 1e-5 and c[0] < c[1] - .01,
          f"99%: {a[0]:.6f}, {a[1]:.6f}; completion: {b[0]:.6f}, {b[1]:.6f}; limit of completion: {c[0]:.4f}, {c[1]:.4f}")
    # (ii) the aligned balanced solution of the flow itself, (7.2), from c(0) = eps w s^{-1/L} to the event c_j = theta
    def event(w, s, Lx, px, j, eps, ths):
        """all c_i at the first time c_j = theta, for each theta (increasing); rfield contains the factor s - u^L"""
        top = s ** (1 / Lx); u = eps * w; t = 0; out = []
        while len(out) < len(ths):
            dt = min(.02 * (eps + t), 5e-3); n = u + dt * rfield(u + dt / 2 * rfield(u, s, Lx, px), s, Lx, px); t += dt
            while len(out) < len(ths) and n[j] >= ths[len(out)] * top[j]:
                a = (ths[len(out)] * top[j] - u[j]) / (n[j] - u[j]); out.append((u + a * (n - u)) / top)
            u = n
            if t > 20: raise RuntimeError("level not reached")
        return np.array(out)
    ths = (.1, .5, .9); epss = (1e-2, 1e-4, 1e-6)
    for Lx, px, s, ws in ((3, 2., [2., 1.8], ([.3, .95], [.6, .8], [.9, .43])), (3, 2., [2., 1.], ([.5, .5],)), (4, 2.5, [2., 1.5, 1.], ([.4, .5, .85], [.3, .9, .5]))):
        s = np.array(s); al = (Lx - 1) / (px - 1); small = 0; dev = 0; wins = []
        for w in map(np.array, ws):
            start([np.diag(w)] * Lx, px); tau = s ** (-1 / (px - 1)) * w ** (-(Lx - px) / (px - 1)); j = int(tau.argmin()); o = np.arange(len(s)) != j; wins.append(j + 1)
            E = np.array([event(w, s, Lx, px, j, e, ths)[:, o] / e for e in epss])                    # (eps, theta, i): c_i / eps
            want = (w * s ** (-1 / Lx))[o] * (1 - tau[j] / tau[o]) ** (-1 / (al - 1))
            small = max(small, (E[-1] * epss[-1]).max()); dev = max(dev, np.abs(E[-1] / want - 1).max())
        check(f"[NUM] C4(ii): p<L, at c_j=theta the other c_i are O(eps) with the predicted factor, L={Lx} p={px:g} s={s.tolist()}", small < 1e-4 and dev < .03,
              f"theta=.1,.5,.9; winners {wins}; eps=1e-6: max other c_i {small:.1e}, rel. deviation from prediction {dev:.1e}")
    for Lx, s, ws in ((2, [2., 1.], ([.5, .5], [.1, .99])), (3, [2., .5], ([.5, .5], [.2, .95])), (3, [2., 1., .5], ([.3, .9, .5],))):
        s = np.array(s); kap = 1 / (Lx - 1); dev = 0; dec = True; small = 0
        for w in map(np.array, ws):
            start([np.diag(w)] * Lx, Lx); E = np.array([event(w, s, Lx, float(Lx), 0, e, ths)[:, 1:] for e in epss]); dec &= bool((np.diff(E, axis=0) < 0).all()); small = max(small, E[-1].max())
            dev = max(dev, np.abs(np.log(E[1] / E[2]) / np.log(epss[1] / epss[2]) - (1 - (s[1:] / s[0]) ** kap)).max())
        check(f"[NUM] C4(ii): p=L, at c_1=theta the other c_i decrease like eps^(1-(s_i/s_1)^kappa), L={Lx} s={s.tolist()}", dec and dev < .02,
              f"theta=.1,.5,.9; eps=1e-6: max other c_i {small:.1e}; max deviation of the exponent {dev:.1e}")
    # early-flow proxy (no factor 1-c^L, no level theta): the smallest tau_i wins
    Lx, px = 3, 2; s = np.array([2., 1.8]); ok = True; rev = 0
    for w1 in np.linspace(.3, .9, 13):
        w = np.array([w1, (1 - w1 ** px) ** (1 / px)]); tau = s ** (-1 / (px - 1)) * w ** (-(Lx - px) / (px - 1))
        if abs(tau[0] / tau[1] - 1) < .03: continue
        start([np.diag(w)] * Lx, px); u = w.copy(); t = 0
        for _ in range(2500):
            g = s * u ** (Lx - 1); dt = .01 * (1 + t); u = u + dt * g ** (1 / (px - 1)) / (g ** (px / (px - 1))).sum() ** (1 / px); t += dt
        ok &= (u[0] > 100 * u[1]) if tau[0] < tau[1] else (u[1] > 100 * u[0]); rev += tau[1] < tau[0]
    check("[NUM] C4(ii), early-flow proxy only: p<L, the winner has the smallest tau_i; reversals occur", ok and rev > 0, f"{rev} reversals")
    # (iii) unbalanced diagonal starts, solutions kept diagonal, run to log(1+t) = 30; v has shape (batch, L, r)
    def dstep(v, s, Lx, px, d):
        def F(v):
            g = np.stack([s * np.prod(np.delete(v, l, 1), 1) for l in range(Lx)], 1); a = np.sign(g) * np.abs(g) ** (1 / (px - 1))
            return a / np.maximum((np.abs(a) ** px).sum(2, keepdims=True) ** (1 / px), 1e-300) - v
        return v + d * F(v + d / 2 * F(v))
    for Lx, px in ((3, 2.), (3, 1.5), (3, 2.5), (4, 3.)):
        s = np.array([2., 1.8, 1.]); B = 60; dl = {2.: .05, 1.5: .15, 2.5: .001, 3.: .01}[px]; ok = True; inside = True
        th = (s[0] / s) ** (1 / (px - 1)) * (2 * dl) ** ((Lx - 1) / (px - 1)); low = (1 + (len(s) - 1) * th ** px) ** (-1 / px)      # theta_j and the lower bound for entry j
        check(f"[NUM] C4(iii): region invariant, theta_j <= delta/2 and entry j > 1/2 (j=1,2,3), L={Lx} p={px:g} delta={dl:g}", (th <= dl / 2).all() and (low > .5).all(),
              "theta_j/delta: " + " ".join(f"{x:.3f}" for x in th / dl) + f"; min bound for entry j {low.min():.4f}")
        def draw(j):       # B tuples from O_j: uniform in the box, kept if every layer has norm below 1
            c = np.where(np.arange(3) == j, rng.uniform(.5, 1, size=(20 * B, Lx, 3)), rng.uniform(-dl, dl, size=(20 * B, Lx, 3)))
            return c[((np.abs(c) ** px).sum(2) < 1).all(1)][:B]
        lay = lambda v: [v[:, l, :, None] * np.eye(3) for l in range(Lx)]; v = np.concatenate([draw(j) for j in range(3)]); lab = np.repeat(np.arange(3), B)
        diag_ = np.arange(3) == lab[:, None, None]; own = np.take_along_axis(v, lab[:, None, None], 2)
        inO = v.shape == (3 * B, Lx, 3) and bool((own > .5).all() and (own < 1).all() and (np.where(diag_, 0, np.abs(v)) < dl).all() and ((np.abs(v) ** px).sum(2) < 1).all())
        w = rng.uniform(.05, 1, size=(300, Lx, 3)); w = w / np.maximum(1, ((w ** px).sum(2) ** (1 / px)).max(1))[:, None, None]
        x = np.concatenate([v, w]); x14 = None; start(lay(x), px)
        for n in range(1500):
            x = dstep(x, s, Lx, px, .02)
            r_ = np.abs(x[:3 * B]); own = np.take_along_axis(r_, lab[:, None, None], 2)[:, :, 0]; oth = np.where(np.arange(3) == lab[:, None, None], 0, r_).max(2)
            inside &= (own > .5 - 1e-9).all() and (oth <= dl + 1e-9).all()
            if n == 699: x14 = x.copy()
        def res(x): a = np.sort(np.abs(x), 2); return (a[:, :, :-1].max((1, 2))) < 1e-3
        end = np.abs(x[:3 * B]).min(1).argmax(1); ok = (oth < 1e-6 * dl).all() and (np.abs(own - 1) < 1e-6).all() and (end == lab).all()
        cnt = np.bincount(np.abs(x[3 * B:]).min(1).argmax(1)[res(x[3 * B:])], minlength=3)
        check(f"[NUM] C4(iii): diagonal starts near mode j converge to mode j (j=1,2,3), starts in O_j, sampled trajectories stay in the region, L={Lx} p={px:g}, log(1+t)=30", ok and inside and inO,
              f"{3*B} starts; 300 random positive diagonal starts: winners {cnt.tolist()}, unfinished at log(1+t)=14/30: {(~res(x14[3*B:])).sum()}/{(~res(x[3*B:])).sum()}")
    s = np.array([2., 1.8, 1.]); out = []
    for px, dl in ((1.5, .3), (2.5, .02)):       # L = 3, j = 3: the first entry of Phi_p at diag(delta,0,0.501) exceeds delta
        v = np.array([dl, 0, .501]); out.append((dl, phi(np.diag(s * v ** 2), px)[0, 0], (v ** px).sum()))
    check("[NUM] C4(iii): larger delta, the region is not invariant, L=3 j=3 (p,delta)=(1.5,0.3),(2.5,0.02)", all(f > d + 1e-3 and n < 1 for d, f, n in out), "first entry of Phi_p: " + ", ".join(f"{f:.4f} > {d:g}" for d, f, _ in out))
    # (iv) rotation law on the solution that keeps the form
    s = np.array([2., 1.8]); x, y = .9, 1e-3; C = y / x ** (s[0] / s[1])        # L = 2, p = 2; the layers have rank one, so the norm is the same for every p
    start([np.array([[x, y], [0, 0]]), np.array([[x, 0], [y, 0]])], 2)
    def F(x, y): d = np.hypot(s[1] * x, s[0] * y); return s[1] * x / d, s[0] * y / d
    while x < 1e6:
        dt = 1e-3 * x; a = F(x, y); b_ = F(x + dt / 2 * a[0], y + dt / 2 * a[1]); x += dt * b_[0]; y += dt * b_[1]
    check("[NUM] C4(iv): rotation law eta = C xi^{s1/s2} on the solution that keeps the form", abs(y / (C * x ** (s[0] / s[1])) - 1) < 1e-4)
    # approximations of a second solution from the limiting start (d = 0) by small positive seeds: L=2, p=4, s=(2,1,0.5); state (xi, eta, d) in both layers, blocks kept separate
    s = np.array([2., 1., .5]); px = 4.; out = []; law = 0
    def F3(u):
        a = np.array([s[1] * u[0], s[0] * u[1]]); mn = np.linalg.norm(a); g3 = s[2] * u[2]; al = 1 / (px - 1)
        n = (mn ** (px * al) + g3 ** (px * al)) ** (1 / px); return np.array([a[0] / mn * mn ** al / n, a[1] / mn * mn ** al / n, g3 ** al / n])
    for k in (0., 1e-3, 1e-6, 1e-9, 1e-12):
        u = np.array([.5, .1, k]); C = u[1] / u[0] ** 2; start([np.array([[.5, .1, 0], [0, 0, k]]), np.array([[.5, 0], [.1, 0], [0, k]])], px)
        for n in range(4000):
            dt = 1 / 4000 if n else 1 / 4000; u = u + dt * F3(u + dt / 2 * F3(u))
        out.append(u[2]); law = max(law, abs(u[1] / (C * u[0] ** 2) - 1))
    check("[NUM] C4(iv) remark: p>L, r=3, missing block d(0)=k has d(1) bounded below as k->0, while d=0 is also a solution", out[0] == 0 and out[-1] > .1 and abs(out[-1] / out[-2] - 1) < 1e-2 and law < 1e-4,
          "L=2 p=4 s=(2,1,.5), (xi,eta)(0)=(.5,.1): d(1) for k=0,1e-3,1e-6,1e-9,1e-12: " + " ".join(f"{x:.4f}" for x in out) + f"; law error {law:.0e}")

GROUPS = [g_basin2, g_cert3, g_basin1, g_cert2, g_A, g_C4, g_lemma, g_b4_full, g_53, g_static, g_b4_exact, g_exact]

def run(i):
    res = []; t = time.time(); STARTS.clear()
    try:
        GROUPS[i](lambda name, ok, info="": res.append((name, bool(ok), str(info))), np.random.default_rng(20261225 + i))
        if STARTS:
            a = np.concatenate(STARTS); res.append((f"[NUM] starts: ||Wbar_l||_p <= 1 for all l and every start used in {GROUPS[i].__name__}", bool((a <= 1 + 1e-12).all()), f"{a.size} start tuples recorded, max norm - 1 = {a.max() - 1:.1e}"))
    except Exception: res.append((f"group {GROUPS[i].__name__} raised", False, traceback.format_exc()))
    return i, res, time.time() - t

if __name__ == "__main__":
    T0 = time.time(); fail = []; total = 0
    pick = [i for i, g in enumerate(GROUPS) if not sys.argv[1:] or g.__name__ in sys.argv[1:]]
    def show(out):
        global total
        i, res, dt = out; print(f"--- {GROUPS[i].__name__} ({dt:.1f}s)", flush=True)
        for name, ok, info in res:
            total += 1; print(("PASS " if ok else "FAIL ") + name + ("  | " + info if info else ""), flush=True)
            if not ok: fail.append(name)
    done = set(); n = min(len(pick), os.cpu_count() or 1, 4)
    try:
        if n < 2: raise OSError
        import multiprocessing as mp
        with mp.Pool(n) as pool:
            for out in pool.imap_unordered(run, pick, chunksize=1): done.add(out[0]); show(out)
    except (OSError, ImportError):          # no process pool available: run the remaining groups serially
        for i in pick:
            if i not in done: show(run(i))
    print(f"{total} checks, {len(fail)} failures, elapsed {time.time() - T0:.1f}s", *fail, sep="\n  " if fail else "")
    sys.exit(1 if fail or not total else 0)
