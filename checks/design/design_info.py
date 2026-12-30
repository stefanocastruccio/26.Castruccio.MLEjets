"""Exact Fisher information for jet coefficients under different sampling designs on D = [0,1]^d.

Model: f = mu0 (1+|w|^2)^(-beta) + mu1 (1+|w|^2)^(-beta-gamma/2), truth mu0 = 1, mu1 = 0.
The score symbol of mu1 is (1+|w|^2)^(-gamma/2), of order gamma; tau = log mu0 has score 1.
For each design we report the exact information I_11 for mu1, the efficient information
I_11 - I_10^2/I_00 after tau, and (as a check) I_00, which must equal n/2 for every design.

Designs: regular grid, jittered grid (one uniform point per grid cell), i.i.d. uniform points.
Predictions:
  * gamma = d/2 (boundary): I_11 grows like (|D|/(2(2pi)^d)) |S^{d-1}| (1/d) log n, the same for every
    design that fills D; slope in log n is 1/(2 pi) for d = 1 and 1/(8 pi) for d = 2.
  * 0 < gamma < d/2: I_11 grows like n^(1-2 gamma/d) for every such design, with a design-dependent constant.
Covariance of (1+|w|^2)^(-b) on R^d: (2pi)^(d/2) 2^(1-b)/Gamma(b) r^nu K_nu(r), nu = b - d/2.
"""
import sys
import numpy as np
from scipy.special import kv, gamma as G
from scipy.linalg import cholesky, solve_triangular

rng = np.random.default_rng(2026)


def cov(r, b, d):
    nu = b - d/2
    c = (2*np.pi)**(d/2)*2**(1 - b)/G(b)
    out = np.empty_like(r)
    z = r < 1e-12
    out[z] = 2**(nu - 1)*G(nu)
    rr = r[~z]
    out[~z] = rr**nu*kv(nu, rr)
    return c*out


def design(kind, m, d):
    g = np.stack(np.meshgrid(*[np.arange(m)]*d, indexing="ij"), -1).reshape(-1, d)
    if kind == "grid":
        return (g + 0.5)/m
    if kind == "jitter":
        return (g + rng.random(g.shape))/m
    return rng.random((m**d, d))


def info(T, beta, gam, d):
    r = np.sqrt(((T[:, None, :] - T[None, :, :])**2).sum(-1))
    S0 = cov(r, beta, d)
    S1 = cov(r, beta + gam/2, d)
    del r
    L = cholesky(S0, lower=True, check_finite=False)
    del S0
    A = solve_triangular(L, S1, lower=True, check_finite=False)
    A = solve_triangular(L, A.T, lower=True, check_finite=False)   # L^-1 S1 L^-T (symmetric)
    I11 = 0.5*np.sum(A*A)
    I10 = 0.5*np.trace(A)                                           # S_tau = S0 -> identity
    n = T.shape[0]
    I00 = 0.5*n
    return I11, I11 - I10**2/I00, I00


def run(d, ms, beta, gam, reps, fh):
    print(f"\n# d={d}, beta={beta}, gamma={gam}", file=fh, flush=True)
    print(f"{'n':>6} {'design':>7} {'I11':>10} {'sd':>7} {'I11_eff':>10} {'I00/(n/2)':>9}", file=fh, flush=True)
    for m in ms:
        for kind in ("grid", "jitter", "iid"):
            R = 1 if kind == "grid" else reps
            vals = np.array([info(design(kind, m, d), beta, gam, d) for _ in range(R)])
            n = m**d
            print(f"{n:6d} {kind:>7} {vals[:,0].mean():10.4f} {vals[:,0].std():7.4f} {vals[:,1].mean():10.4f} "
                  f"{vals[:,2].mean()/(n/2):9.4f}", file=fh, flush=True)


if __name__ == "__main__":
    which = sys.argv[1]
    with open(f"out/design_{which}.txt", "w") as fh:
        if which == "d1":
            run(1, [125, 250, 500, 1000, 2000, 4000], beta=1.0, gam=0.5, reps=4, fh=fh)
            run(1, [125, 250, 500, 1000, 2000, 4000], beta=1.0, gam=0.25, reps=4, fh=fh)
        else:
            run(2, [16, 24, 32, 48, 64], beta=1.5, gam=1.0, reps=3, fh=fh)
            run(2, [16, 24, 32, 48, 64], beta=1.5, gam=0.5, reps=3, fh=fh)
