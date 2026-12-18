"""Misspecification beyond the jet (Theorem M-semipar), d = 1, D = [0,1].

Working family: exponential (Ornstein--Uhlenbeck) model, spectral density phi (alpha^2 + w^2)^-1, i.e. covariance
phi (pi/alpha) exp(-alpha |r|); the jet is phi alone. For alpha fixed, the MLE of phi is closed form and computed in O(n)
by the Markov property; for alpha estimated, the profile likelihood is maximized over a grid of alpha.

Truths (leading coefficient phi_star = 1 in both):
  'samejet'  f = 0.5 (1+w^2)^-1 + 0.5 (4+w^2)^-1, a mixture that is not in the working family but has the same jet
             (deviation of relative order 2 > d/2); Theorem semipar predicts sqrt(n/2) (log phi_hat - 0) -> N(0,1).
  'shortjet' f = (1+w^2)^-1 + 0.5 (1+w^2)^-(9/8), whose second term has relative order 1/4 < d/2: the working family
             misses part of the jet, and the normalized error should drift (bias growing like n^(1/4)).
Designs: regular grid and jittered grid. Reported: mean and sd of sqrt(n/2) log phi_hat over replicates.
"""
import sys
import numpy as np
from scipy.linalg import cholesky
sys.path.insert(0, '../design')
from design_info import cov
rng = np.random.default_rng(7)


def ou_path(t, a, var):
    """Stationary OU with covariance var exp(-a |r|) at sorted points t."""
    y = np.empty(len(t)); y[0] = rng.normal()*np.sqrt(var)
    rho = np.exp(-a*np.diff(t))
    e = rng.normal(size=len(t)-1)*np.sqrt(var*(1-rho**2))
    for i in range(1, len(t)):
        y[i] = rho[i-1]*y[i-1] + e[i-1]
    return y


def phi_hat(t, y, a):
    """MLE of phi in the model with covariance phi (pi/a) exp(-a|r|), alpha = a fixed; also the max log-likelihood."""
    rho = np.exp(-a*np.diff(t))
    q = y[0]**2 + np.sum((y[1:] - rho*y[:-1])**2/(1-rho**2))
    n = len(t)
    ph = q/n*a/np.pi
    logdet = n*np.log(ph*np.pi/a) + np.sum(np.log(1-rho**2))
    return ph, -0.5*(logdet + n)


def design(kind, n):
    g = np.arange(n)
    t = (g + (0.5 if kind == 'grid' else rng.random(n)))/n
    return np.sort(t)


def run(truth, kind, n, reps, alphas):
    t = design(kind, n)
    if truth == 'shortjet':
        r = np.abs(t[:, None] - t[None, :])
        Lc = cholesky(cov(r, 1.0, 1) + 0.5*cov(r, 9/8, 1) + 1e-10*np.eye(n), lower=True)
    out = {a: [] for a in alphas}; out['joint'] = []
    agrid = np.exp(np.linspace(np.log(0.05), np.log(50), 120))
    for _ in range(reps):
        if truth == 'samejet':
            y = ou_path(t, 1.0, 0.5*np.pi) + ou_path(t, 2.0, 0.5*np.pi/2)
        else:
            y = Lc @ rng.normal(size=n)
        for a in alphas:
            out[a].append(np.sqrt(n/2)*np.log(phi_hat(t, y, a)[0]))
        if truth == 'samejet':
            ll = [phi_hat(t, y, a) for a in agrid]
            out['joint'].append(np.sqrt(n/2)*np.log(max(ll, key=lambda z: z[1])[0]))
    return {k: (np.mean(v), np.std(v)) for k, v in out.items() if v}


if __name__ == '__main__':
    alphas = [1.0, 5.0]
    with open('out/misspec.txt', 'w') as fh:
        for truth, ns, reps in (('samejet', [1000, 10000, 100000], 1000), ('shortjet', [250, 1000, 4000], 400)):
            print(f"\n# truth = {truth}; entries: mean / sd of sqrt(n/2) log phi_hat (prediction for samejet: 0 / 1)", file=fh, flush=True)
            for kind in ('grid', 'jitter'):
                for n in ns:
                    res = run(truth, kind, n, reps if n < 100000 else reps//4, alphas)
                    print(f"{kind:>7} n={n:6d} " + "  ".join(f"{('alpha='+str(k)) if k != 'joint' else 'alpha joint'}: {m:6.3f} / {s:5.3f}"
                                                         for k, (m, s) in res.items()), file=fh, flush=True)
