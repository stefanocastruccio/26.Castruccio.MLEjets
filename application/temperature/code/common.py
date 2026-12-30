"""Model code for the temperature application (d = 2, irregular station design, Matern + nugget, linear mean by REML).

Conventions: km; Matern covariance sigma^2 M_nu(alpha r), M_nu(x) = 2^{1-nu}/Gamma(nu) x^nu K_nu(x); phi = sigma^2 alpha^{2 nu};
spectral density (K(x) = int e^{i w.x} f(w) dw) f = C_nu phi (alpha^2 + |w|^2)^{-nu-1}, C_nu = nu/pi (d = 2).
Noise N(0, s2e) independent. g = s2e/sigma^2. Mean X b with X = [1, x, y] (REML).
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')
import numpy as np
from scipy.special import kv, k1, gammaln
from scipy.linalg import cho_factor, cho_solve, solve_triangular
from scipy.optimize import minimize
from scipy.spatial.distance import pdist, squareform

LA_B = (np.log(1 / 5000), np.log(1 / 5))
LG_B = (np.log(1e-6), np.log(100.0))
NU_B = (0.1, 2.5)


def matern_corr(r, nu):
    r = np.asarray(r, float)
    out = np.ones_like(r)
    m = r > 0
    if nu == 0.5:
        out[m] = np.exp(-r[m]); return out
    if nu == 1.5:
        out[m] = (1 + r[m]) * np.exp(-r[m]); return out
    if nu == 1.0:                       # x K_1(x), same function as the general branch, about 5 times faster
        out[m] = r[m] * k1(r[m]); return out
    rm = np.minimum(r[m], 700.0)
    out[m] = np.exp((1 - nu) * np.log(2) - gammaln(nu) + nu * np.log(rm)) * kv(nu, rm)
    return out


def dist(x, y):
    return squareform(pdist(np.column_stack([x, y])))


def design_matrix(x, y):
    return np.column_stack([np.ones_like(x), x / 100.0, y / 100.0])


def _reml(z, X, R):
    """REML pieces for covariance sigma^2 R, sigma^2 profiled. Returns nll, s2, chol, beta."""
    n, p = X.shape
    c = cho_factor(R, lower=True, check_finite=False)
    RiX = cho_solve(c, X, check_finite=False)
    Riz = cho_solve(c, z, check_finite=False)
    A = X.T @ RiX
    ca = cho_factor(A, lower=True, check_finite=False)
    b = cho_solve(ca, X.T @ Riz, check_finite=False)
    q = z @ Riz - (X.T @ Riz) @ b
    s2 = q / (n - p)
    logdet = 2 * np.sum(np.log(np.diag(c[0])))
    logdetA = 2 * np.sum(np.log(np.diag(ca[0])))
    nll = 0.5 * ((n - p) * np.log(s2) + logdet + logdetA + (n - p))
    return nll, s2, c, b


def corr_matrix(Dm, la, lg, nu):
    R = matern_corr(np.exp(la) * Dm, nu)
    R[np.diag_indices_from(R)] += np.exp(lg)
    return R


def fit(x, y, z, nu=None, starts=((np.log(1 / 200), np.log(0.3)),), Dm=None):
    """REML. nu fixed (float) or free (None: then each start is (la, lg, nu))."""
    Dm = dist(x, y) if Dm is None else Dm
    X = design_matrix(x, y)
    free = nu is None

    def f(p):
        try:
            return _reml(z, X, corr_matrix(Dm, p[0], p[1], p[2] if free else nu))[0]
        except (np.linalg.LinAlgError, ValueError):
            return 1e10
    best = None
    bounds = [LA_B, LG_B] + ([NU_B] if free else [])
    for s in starts:
        s = np.array(s, float)[:len(bounds)]
        if free and len(s) == 2:
            s = np.r_[s, 0.5]
        r = minimize(f, s, method='L-BFGS-B', bounds=bounds, options={'ftol': 1e-12, 'gtol': 1e-7, 'maxiter': 300})
        if best is None or r.fun < best.fun:
            best = r
    p = best.x
    v = p[2] if free else nu
    nll, s2, c, b = _reml(z, X, corr_matrix(Dm, p[0], p[1], v))
    la, lg = p[0], p[1]
    return dict(la=la, lg=lg, nu=v, ls2=np.log(s2), lphi=np.log(s2) + 2 * v * la, s2e=s2 * np.exp(lg), nll=nll, b=b,
                abound=min(la - LA_B[0], LA_B[1] - la) < 0.02, gbound=lg - LG_B[0] < 0.05, nev=best.nfev,
                nubound=free and min(v - NU_B[0], NU_B[1] - v) < 0.02)


def info(x, y, la, nu, s2, s2e, full=False, Dm=None, eps=1e-4):
    """Exact expected REML information. full=False: (log phi, s2e) with alpha fixed; True: (log phi, log alpha, s2e)."""
    Dm = dist(x, y) if Dm is None else Dm
    X = design_matrix(x, y)
    n = len(x)
    S0 = s2 * matern_corr(np.exp(la) * Dm, nu)
    S = S0 + s2e * np.eye(n)
    Si = np.linalg.inv(S)
    SiX = Si @ X
    P = Si - SiX @ np.linalg.solve(X.T @ SiX, SiX.T)
    dS = [S0]
    if full:   # d Sigma / d log alpha at fixed phi: sigma^2 = phi alpha^{-2 nu}
        def sig(l):
            return s2 * np.exp(-2 * nu * (l - la)) * matern_corr(np.exp(l) * Dm, nu)
        dS.append((sig(la + eps) - sig(la - eps)) / (2 * eps))
    dS.append(np.eye(n))
    PD = [P @ d for d in dS]
    k = len(dS)
    I = np.empty((k, k))
    for i in range(k):
        for j in range(i, k):
            I[i, j] = I[j, i] = 0.5 * np.sum(PD[i] * PD[j].T)
    return I


def asym_info_lphi(n, area, la, nu, phi, s2e, d=2):
    """Leading-order information about log phi from Theorem 4(a)(i) (Part II, attained to first order on designs without large
    gaps): I = 1/2 int min{|D|/(2 pi)^d, n f(w)/s2e} dw, score symbol s_tau = 1, f = (nu/pi) phi (alpha^2 + |w|^2)^{-nu-1} (d = 2)."""
    from scipy.integrate import quad
    al2 = np.exp(2 * la)
    cap = area / (2 * np.pi) ** 2
    g = lambda w: min(cap, n * (nu / np.pi) * phi * (al2 + w * w) ** (-nu - 1) / s2e) * w
    Nn = noise_crossover(n, area, phi, nu, s2e)
    v1 = quad(g, 0, Nn, limit=200)[0] + quad(g, Nn, np.inf, limit=200)[0]
    return 0.5 * 2 * np.pi * v1


def score_blocks(x, y, Dm, la, nu, s2, s2e, designs, L=None, eps=1e-4):
    """First-order (linearised) joint moments of the REML scores of nested designs, all at one parameter value (Sigma = full-
    density fit), in the coordinates (log phi, log alpha, s2e).
    designs: list of index arrays (subsets of 0..n-1). Returns I (list of 3x3 expected informations), G (3m x 3m Gaussian
    covariance of the scores of all designs, = 1/2 tr(Q_j^s S Q_k^t S)), H (3m x 3m, sum_i d_j^s[i] d_k^t[i] with d = diag(L' Q L)),
    so that under z - X b = L w, w i.i.d. with excess kurtosis kappa, Cov(scores) = G + kappa/4 H (a parametric sandwich)."""
    S0 = s2 * matern_corr(np.exp(la) * Dm, nu)
    S = S0 + s2e * np.eye(len(x))
    L = np.linalg.cholesky(S) if L is None else L
    def sig(l, D):
        return s2 * np.exp(-2 * nu * (l - la)) * matern_corr(np.exp(l) * D, nu)
    Q, Ds, I = [], [], []
    for i in designs:
        D = Dm[np.ix_(i, i)]
        Ss = S[np.ix_(i, i)]
        X = design_matrix(x[i], y[i])
        Si = np.linalg.inv(Ss)
        SiX = Si @ X
        P = Si - SiX @ np.linalg.solve(X.T @ SiX, SiX.T)
        dS = [S0[np.ix_(i, i)], (sig(la + eps, D) - sig(la - eps, D)) / (2 * eps), np.eye(len(i))]
        Qs = [P @ d @ P for d in dS]
        Q.append(Qs)
        Li = L[i, :]
        Ds.append([np.sum(Li * (q @ Li), axis=0) for q in Qs])
        PD = [P @ d for d in dS]
        I.append(np.array([[0.5 * np.sum(PD[a] * PD[b].T) for b in range(3)] for a in range(3)]))
    m = len(designs)
    G = np.zeros((3 * m, 3 * m)); H = np.zeros_like(G)
    for s in range(m):
        for t in range(s, m):
            Sst = S[np.ix_(designs[s], designs[t])]
            A = [q @ Sst for q in Q[s]]               # n_s x n_t
            B = [q @ Sst.T for q in Q[t]]             # n_t x n_s
            for j in range(3):
                for k in range(3):
                    G[3 * s + j, 3 * t + k] = G[3 * t + k, 3 * s + j] = 0.5 * np.sum(A[j] * B[k].T)
                    H[3 * s + j, 3 * t + k] = H[3 * t + k, 3 * s + j] = Ds[s][j] @ Ds[t][k]
    return I, G, H


def innovations(x, y, z, fr, Dm=None):
    Dm = dist(x, y) if Dm is None else Dm
    X = design_matrix(x, y)
    S = np.exp(fr['ls2']) * corr_matrix(Dm, fr['la'], fr['lg'], fr['nu'])
    L = np.linalg.cholesky(S)
    return solve_triangular(L, z - X @ fr['b'], lower=True)


def simulate(x, y, fr, rng, Dm=None):
    Dm = dist(x, y) if Dm is None else Dm
    X = design_matrix(x, y)
    S = np.exp(fr['ls2']) * corr_matrix(Dm, fr['la'], fr['lg'], fr['nu'])
    return X @ fr['b'] + np.linalg.cholesky(S) @ rng.standard_normal(len(x))


def noise_crossover(n, area, phi, nu, s2e):
    """N_n with n f(N)/|D| = s2e/(2 pi)^2, f ~ C_nu phi N^{-2nu-2}."""
    return (n * (nu / np.pi) * phi * (2 * np.pi) ** 2 / (area * s2e)) ** (1 / (2 * nu + 2))


# ------------------------------------------------------------------ quadrature (closed-form) estimator, d = 2, J = 0
A0, A1, RAMP = 0.125, 0.875, 0.25


def _psi(x):
    out = np.zeros_like(x, dtype=float)
    m = x > 0
    out[m] = np.exp(-1.0 / x[m])
    return out


def chi1(t):
    t = np.asarray(t, float)
    a, b = _psi((t - A0) / RAMP), _psi(1.0 - (t - A0) / RAMP)
    s1 = a / (a + b)
    a, b = _psi((A1 - t) / RAMP), _psi(1.0 - (A1 - t) / RAMP)
    return s1 * a / (a + b)


class Quad:
    """Quadrature estimator on the rectangle dom = (x0, x1, y0, y1) with basis Matern(nu, alpha_b), phi = 1."""
    def __init__(self, dom, nu, alpha_b, jmax_cont=10, step=1.0, lattice='index'):
        """lattice='index' (stage 1): band by the index norm |j| = (j1^2 + j2^2)^{1/2}, Lx = Ly assumed in the side length.
        lattice='iso' (stage 2, rectangle far from square): band by the physical frequency, in units of 2 pi / Lbar,
        Lbar = (Lx Ly)^{1/2}: rho(j) = |k| Lbar / (2 pi); the lattice (2 pi / Lx) Z x (2 pi / Ly) Z has one point per unit area in rho."""
        self.x0, self.x1, self.y0, self.y1 = dom
        self.Lx, self.Ly = self.x1 - self.x0, self.y1 - self.y0
        self.area = self.Lx * self.Ly
        self.Lbar = np.sqrt(self.area)
        self.nu, self.ab, self.lattice = nu, alpha_b, lattice
        J1 = jmax_cont if lattice == 'index' else int(np.ceil(jmax_cont * self.Lx / self.Lbar)) + 1
        J2 = jmax_cont if lattice == 'index' else int(np.ceil(jmax_cont * self.Ly / self.Lbar)) + 1
        J = []
        for j1 in range(-J1, J1 + 1):
            for j2 in range(0, J2 + 1):
                if (j2 > 0 or j1 > 0):
                    J.append((j1, j2))
        J = np.array(J)
        K = 2 * np.pi * np.column_stack([J[:, 0] / self.Lx, J[:, 1] / self.Ly])
        jn = np.hypot(J[:, 0], J[:, 1]) if lattice == 'index' else np.hypot(K[:, 0], K[:, 1]) * self.Lbar / (2 * np.pi)
        keep = jn <= jmax_cont
        self.J, self.K, self.jn = J[keep], K[keep], jn[keep]
        self.Bc = self._cont_regressors(step)

    def _acorr(self, L, step):
        t = np.arange(0, L + step / 2, step)
        c = chi1(t / L)
        a = np.correlate(c, c, 'full') * step        # lags -(m-1)..(m-1)
        u = step * np.arange(-(len(c) - 1), len(c))
        return u, a

    def _cont_regressors(self, step):
        u1, a1 = self._acorr(self.Lx, step)
        u2, a2 = self._acorr(self.Ly, step)
        m1, m2 = a1 > 1e-14 * a1.max(), a2 > 1e-14 * a2.max()
        u1, a1, u2, a2 = u1[m1], a1[m1], u2[m2], a2[m2]
        Kb = self.ab ** (-2 * self.nu) * matern_corr(self.ab * np.hypot(u1[:, None], u2[None, :]), self.nu)
        W = (a1[:, None] * a2[None, :]) * Kb * step * step
        C1 = np.cos(np.outer(u1, np.unique(self.K[:, 0])))
        C2 = np.cos(np.outer(u2, np.unique(self.K[:, 1])))
        M = C1.T @ W @ C2
        i1 = np.searchsorted(np.unique(self.K[:, 0]), self.K[:, 0])
        i2 = np.searchsorted(np.unique(self.K[:, 1]), self.K[:, 1])
        return M[i1, i2]

    def coeffs(self, x, y, sel):
        tx, ty = (x - self.x0) / self.Lx, (y - self.y0) / self.Ly
        w = self.area / len(x) * chi1(tx) * chi1(ty)
        return w[:, None] * np.exp(-1j * (np.outer(x, self.K[sel, 0]) + np.outer(y, self.K[sel, 1])))

    def band(self, n, kind, nu):
        if kind == 'a':
            beta = nu + 1
            a = 0.95 * 2 / (2 * beta + 1)
            jm = max(3, int(np.floor(n ** (a / 2) / 4)))
        else:
            h = np.sqrt(self.area / n)
            L = self.Lx if self.lattice == 'index' else self.Lbar
            jm = int(np.floor(0.8 * L / (2 * h)))
            if self.lattice == 'iso':
                jm = max(3, jm)
        return (self.jn >= 2) & (self.jn <= jm + 1e-9)

    def estimate(self, x, y, z, kind='a', Dm=None, model=None):
        """Returns (log phi-hat, #K, and, if model = (Sigma) given, the exact Gaussian (E qhat, SD qhat) under it)."""
        n = len(x)
        sel = self.band(n, kind, self.nu)
        C = self.coeffs(x, y, sel)
        X = design_matrix(x, y)
        Mp = np.eye(n) - X @ np.linalg.solve(X.T @ X, X.T)
        r = Mp @ z
        if kind == 'a':
            B = self.Bc[sel]
        else:
            Dm = dist(x, y) if Dm is None else Dm
            Kb = self.ab ** (-2 * self.nu) * matern_corr(self.ab * Dm, self.nu)
            B = np.real(np.sum(np.conj(C) * (Kb @ C), axis=0))
        Xk = C.T @ r
        q = np.mean(np.abs(Xk) ** 2 / B)
        out = dict(lq=np.log(q), nk=int(sel.sum()))
        if model is not None:
            SR = Mp @ model @ Mp
            S = np.conj(C).T @ SR @ C
            P = C.T @ SR @ C
            W = 1.0 / B
            m = np.mean(np.real(np.diag(S)) * W)
            var = (W @ (np.abs(S) ** 2 + np.abs(P) ** 2) @ W) / len(B) ** 2
            out.update(Eq=m, sdlq=np.sqrt(var) / m)
        return out
