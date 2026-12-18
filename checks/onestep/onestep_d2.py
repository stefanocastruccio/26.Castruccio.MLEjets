"""
One-step estimator check (manuscript Section 6), d = 2, Matern nu = 1/2 (beta0 = 1.5), unknown smoothness, range a NUISANCE
held at a wrong value alpha_b = 6 (truth alpha = 4, phi = sigma^2 alpha^(2 nu) = 1). Jet coordinates (tau, beta), tau = log mu0.
Per replicate, on the same data (exact simulation on the m x m grid of [0,1)^2):
  pilot   : closed-form localized least squares with unknown nu (Whittle-profile over a nu grid + Gauss-Newton), as in
            Castruccio (2026), Section 4.2, here with the single regressor b0 (in d = 2 only mu0 is in the jet)
  onestep : one Fisher-scoring step on the exact likelihood of the model f = e^tau (alpha_b^2 + |w|^2)^-beta, from the pilot
  twostep : a second Fisher-scoring step
  mle     : exact MLE over (tau, beta) in the same model (tau profiled in closed form, beta by bounded 1-d search)
Steps that would leave the parameter set are halved.
Prediction (Theorem 18 and Corollary 17): onestep and mle agree to first order and attain the bound, whose finite-n proxy is the exact
inverse information at the truth; the pilot is less efficient. Output per m: sd of beta_hat and of the centered tau^c, and the bound.
"""
import numpy as np, sys, time, os
from scipy.linalg import cho_factor, cho_solve
from scipy.spatial.distance import pdist, squareform
from scipy.interpolate import CubicSpline
from scipy.optimize import minimize_scalar
from common import Cnu, matern_cov, Localized

d, nu0, al, alb, phi = 2, 0.5, 4.0, 6.0, 1.0
beta0 = nu0 + d/2; tau0 = np.log(phi*Cnu(nu0, d))
ms = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [16, 24, 32]
reps = int(sys.argv[2]) if len(sys.argv) > 2 else 300
os.makedirs('out', exist_ok=True)

def G(D, beta, alpha):     # covariance with spectral density (alpha^2+|w|^2)^-beta (leading coefficient 1)
    v = beta - d/2; return matern_cov(D, v, alpha, 1/(alpha**(2*v)*Cnu(v, d)))

for m in ms:
    n = m*m; h = 1/m; Lh = np.log(1/h)
    g = (np.arange(m) + 0.5)/m; X = np.stack(np.meshgrid(g, g, indexing='ij'), -1).reshape(-1, 2); D = squareform(pdist(X))
    jit = 1e-10*np.eye(n)
    # truth and the exact information bound at the truth, coordinates (tau^c, beta) [tau^c centered at log(1/h)]
    S0 = np.exp(tau0)*G(D, beta0, al); Lt = np.linalg.cholesky(S0 + jit)
    e = 1e-4; dS = np.exp(tau0)*(G(D, beta0+e, al) - G(D, beta0-e, al))/(2*e)
    c0 = cho_factor(S0 + jit); Ab = cho_solve(c0, dS + 2*Lh*S0)   # centered beta derivative
    Ib = np.array([[n/2, 0.5*np.trace(Ab)], [0.5*np.trace(Ab), 0.5*np.sum(Ab*Ab.T)]])
    bound = np.sqrt(np.diag(np.linalg.inv(Ib)))                    # sd of (tau^c, beta)
    # pilot machinery (localized least squares, unknown nu)
    L = Localized(m, d, q=1)
    nus = np.linspace(nu0 - 0.3, nu0 + 0.3, 31)
    Bg = np.array([L.Bvar(matern_cov(L.R, v, alb, 1/(alb**(2*v)*Cnu(v, d)))) for v in nus])
    spl = CubicSpline(nus, Bg, axis=0)
    def pilot(I):
        best, vp = np.inf, nus[0]
        for k, v in enumerate(nus):
            b0 = Bg[k]; mu = np.mean(I/b0); ll = np.sum(np.log(mu*b0) + I/(mu*b0))
            if ll < best: best, vp = ll, v
        b0p = spl(vp); th0 = np.array([np.mean(I/b0p), vp]); th = th0.copy()
        for _ in range(10):
            b0 = spl(th[1]); e0 = spl(th[1], 1); Jm = np.stack([b0, th[0]*e0], 1)/b0p[:, None]
            st = np.linalg.lstsq(Jm, (I - th[0]*b0)/b0p, rcond=None)[0]; th = th + st
            th[1] = np.clip(th[1], nus[0], nus[-1])
            if th[0] <= 0: break
            if abs(st[1]) < 1e-9: break
        if not th[0] > 0:                                          # Gauss-Newton failed: keep the profile-Whittle grid value
            th = th0; open(f'out/pilot_fallback_m{m}.txt', 'a').write(f'{r}\n')
        return np.log(th[0]), th[1] + d/2                          # (tau, beta)
    def score_info(y, tau, beta):
        Gb = G(D, beta, alb); S = np.exp(tau)*Gb
        dGb = (G(D, beta+e, alb) - G(D, beta-e, alb))/(2*e)
        c = cho_factor(S + jit); a = cho_solve(c, y); A1 = cho_solve(c, np.exp(tau)*dGb)
        sc = np.array([0.5*(y @ a - n), 0.5*(a @ (np.exp(tau)*dGb) @ a - np.trace(A1))])
        I = np.array([[n/2, 0.5*np.trace(A1)], [0.5*np.trace(A1), 0.5*np.sum(A1*A1.T)]])
        return sc, I
    def scoring_step(y, tau, beta):
        # Fisher scoring step; a step that leaves the parameter set (nu = beta - d/2 in [0.05, 3]) is halved (asymptotically never)
        sc, Iex = score_info(y, tau, beta); st = np.linalg.solve(Iex, sc); lam = 1.0
        while not (0.05 <= beta + lam*st[1] - d/2 <= 3.0): lam /= 2
        return tau + lam*st[0], beta + lam*st[1]
    def mle(y):
        def negprof(beta):
            c = cho_factor(G(D, beta, alb) + jit); q = y @ cho_solve(c, y)
            return 0.5*(n*np.log(q/n) + 2*np.sum(np.log(np.diag(c[0]))))
        r = minimize_scalar(negprof, bounds=(beta0-0.4, beta0+0.4), method='bounded', options={'xatol': 1e-7})
        b = r.x; c = cho_factor(G(D, b, alb) + jit); return np.log(y @ cho_solve(c, y)/n), b
    fn = f'out/onestep_d2_m{m}.txt'
    done = len(np.loadtxt(fn, ndmin=2)) if os.path.exists(fn) and os.path.getsize(fn) > 0 else 0
    rng_base = 1000*m; t0 = time.time()
    with open(fn, 'a') as fh:
        for r in range(done, reps):
            rng = np.random.default_rng([rng_base, r]); y = Lt @ rng.standard_normal(n)
            Yf = np.zeros((L.M,)*d); Yf[:m, :m] = y.reshape(m, m); I_per = L.coeffs(Yf)
            tp, bp = pilot(I_per)
            to, bo = scoring_step(y, tp, bp)
            t2, b2 = scoring_step(y, to, bo)
            tm, bm = mle(y)
            fh.write(' '.join(f'{x:.12g}' for x in (tp, bp, to, bo, t2, b2, tm, bm)) + '\n'); fh.flush()
    A = np.loadtxt(fn, ndmin=2)[:reps]
    cen = lambda t, b: t - 2*(b - beta0)*Lh
    res = {}
    for k, name in enumerate(('pilot', 'onestep', 'twostep', 'mle')):
        t, b = A[:, 2*k], A[:, 2*k+1]; res[name] = (cen(t, b), b)
    line = f"m={m:3d} n={n:5d} reps={len(A)} | bound sd(tau^c,beta)=({bound[0]:.4f},{bound[1]:.4f})"
    for name, (tc, b) in res.items():
        line += f" | {name}: sd(tau^c)={tc.std():.4f} sd(beta)={b.std():.4f} mean(beta)={b.mean():.4f}"
    line += f" | corr(onestep,mle) beta={np.corrcoef(res['onestep'][1], res['mle'][1])[0,1]:.4f}"
    line += f" | max|onestep-mle| beta={np.max(np.abs(res['onestep'][1]-res['mle'][1])):.2e} | {(time.time()-t0)/max(reps-done,1):.2f}s/rep"
    print(line, flush=True)
