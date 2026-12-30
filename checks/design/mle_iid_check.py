"""Theorem 5 check (d = 2, Matern nu = 1/2 known, i.i.d. uniform design on [0,1]^2): the maximum likelihood estimator of the leading
coefficient with the inverse range fixed at a wrong value (alpha_b = 6, truth alpha = 4) has standard deviation close to sqrt(2/n) for
every design. With the range fixed, the MLE of phi is closed form, phi_hat = Y' R_b^-1 Y / n, with R_b the correlation matrix at alpha_b,
and tau_hat - tau = log(phi_hat * c_b / c_0) where the constants make tau = log(phi) comparable; we report sd(log phi_hat)*sqrt(n/2).
A new design is drawn for each replicate."""
import numpy as np
from scipy.linalg import cho_factor, cho_solve
rng = np.random.default_rng(11)
alpha0, alpha_b, reps = 4.0, 6.0, 300
print(f"{'n':>6} {'sd*sqrt(n/2)':>13} {'mean bias/sd':>13}")
for n in (256, 576, 1024, 2048):
    est = []
    for _ in range(reps):
        T = rng.random((n, 2))
        r = np.sqrt(((T[:, None] - T[None]) ** 2).sum(-1))
        L = np.linalg.cholesky(np.exp(-alpha0 * r))              # phi0 = sigma^2 alpha^{2 nu} = 1 -> sigma^2 = 1/alpha0
        Y = L @ rng.standard_normal(n) / np.sqrt(alpha0)
        cf = cho_factor(np.exp(-alpha_b * r))
        s2 = Y @ cho_solve(cf, Y) / n                             # MLE of sigma^2 under alpha_b
        est.append(np.log(s2 * alpha_b))                         # log phi_hat, phi = sigma^2 alpha^{2nu}
    est = np.array(est)
    print(f"{n:6d} {est.std()*np.sqrt(n/2):13.3f} {est.mean()/est.std():13.3f}", flush=True)
