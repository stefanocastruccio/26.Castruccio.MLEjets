"""
Joint maximum likelihood check (manuscript Theorem 22), d = 2, Matern nu = 1/2 KNOWN, truth alpha = 4, phi = sigma^2 alpha^(2 nu) = 1.
Per replicate on the m x m grid of [0,1)^2 (exact simulation): the MLE over (tau, alpha) with tau = log(C_nu phi), alpha in [1, 30]
(tau profiled in closed form, alpha by bounded 1-d search in log alpha), and the MLE of tau with alpha fixed at alpha_b = 6.
Prediction: sd of tau_hat (joint) ~ sqrt(2/n), the same as with alpha fixed; the spread of alpha_hat does not shrink with m;
corr(tau_hat, alpha_hat) -> 0.
"""
import numpy as np, sys, os, time
from scipy.linalg import cho_factor, cho_solve
from scipy.spatial.distance import pdist, squareform
from scipy.optimize import minimize_scalar
from common import Cnu, matern_cov
d, nu, al, alb, phi = 2, 0.5, 4.0, 6.0, 1.0
beta = nu + d/2; tau0 = np.log(phi*Cnu(nu, d))
ms = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [16, 24, 32]
reps = int(sys.argv[2]) if len(sys.argv) > 2 else 200
os.makedirs('out', exist_ok=True)
def G(D, alpha):  # covariance with spectral density (alpha^2+|w|^2)^-beta
    return matern_cov(D, nu, alpha, 1/(alpha**(2*nu)*Cnu(nu, d)))
for m in ms:
    n = m*m; g = (np.arange(m)+.5)/m; X = np.stack(np.meshgrid(g, g, indexing='ij'), -1).reshape(-1, 2); D = squareform(pdist(X)); jit = 1e-10*np.eye(n)
    Lt = np.linalg.cholesky(np.exp(tau0)*G(D, al) + jit); cb = cho_factor(G(D, alb) + jit)
    fn = f'out/jointmle_d2_m{m}.txt'; done = len(np.loadtxt(fn, ndmin=2)) if os.path.exists(fn) and os.path.getsize(fn) > 0 else 0
    t0 = time.time()
    with open(fn, 'a') as fh:
        for r in range(done, reps):
            y = Lt @ np.random.default_rng([7, m, r]).standard_normal(n)
            def negprof(la):
                c = cho_factor(G(D, np.exp(la)) + jit); q = y @ cho_solve(c, y)
                return 0.5*(n*np.log(q/n) + 2*np.sum(np.log(np.diag(c[0]))))
            res = minimize_scalar(negprof, bounds=(np.log(1.0), np.log(30.0)), method='bounded', options={'xatol': 1e-6})
            a_hat = np.exp(res.x); c = cho_factor(G(D, a_hat) + jit); t_joint = np.log(y @ cho_solve(c, y)/n)
            t_fix = np.log(y @ cho_solve(cb, y)/n)
            fh.write(f'{t_joint:.12g} {a_hat:.12g} {t_fix:.12g}\n'); fh.flush()
    A = np.loadtxt(fn, ndmin=2)[:reps]
    print(f"m={m:3d} n={n:5d} reps={len(A)} | bound sd(tau)=sqrt(2/n)={np.sqrt(2/n):.4f} | joint: sd(tau)={A[:,0].std(ddof=1):.4f} "
          f"mean(tau-tau0)={A[:,0].mean()-tau0:+.4f} | alpha fixed: sd(tau)={A[:,2].std(ddof=1):.4f} mean(tau-tau0)={A[:,2].mean()-tau0:+.4f} "
          f"| alpha_hat: median {np.median(A[:,1]):.2f} IQR [{np.percentile(A[:,1],25):.2f},{np.percentile(A[:,1],75):.2f}] at bound {np.mean(A[:,1]>29.9):.2f} "
          f"| corr(tau_joint, log alpha_hat)={np.corrcoef(A[:,0], np.log(A[:,1]))[0,1]:+.3f} | {(time.time()-t0)/max(reps-done,1):.2f}s/rep", flush=True)
