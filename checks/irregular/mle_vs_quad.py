"""Irregular designs in d = 1: maximum likelihood against the quadrature (tapered quadratic, closed-form) estimator of the
leading coefficient tau = log phi, phi = sigma^2 alpha^{2 nu}, with the smoothness known.

Truth: Matern(nu), inverse range alpha0 = 4, phi = 1 (tau = 0), on [0,1]; exact Gaussian simulation by Cholesky.
Designs: grid, jittered grid (tau = 1/2), stratified (tau = 1), i.i.d. uniform; a new design for every replicate.
Estimators of tau (columns of the output, in this order):
  mle_true   maximum likelihood with the inverse range fixed at the truth (closed form: log(Y'R^{-1}Y / n) + const)
  mle_b      maximum likelihood with the inverse range fixed at the wrong value alpha_b = 6
  q_a        quadrature estimator on the band allowed by the note's theorem, N = (pi/2) h^{-a}, a = 0.95 a_thr
             (J = 0: mu_hat = mean_k |X_k|^2 / B_k, tau_hat = log mu_hat; basis b0 = Matern(nu, alpha_b) with phi = 1)
  q_full     the same on the full band 2 <= j <= n/4 (N = pi/(2h))
  q_full_ex  the full band with the exact design regressors B_k = Q_k(b0) of the note's Proposition 'Exact model'
  os_a, os_full, os_full_ex   one Fisher-scoring step in tau from q_a, q_full, q_full_ex on the likelihood with the range fixed at alpha_b
Regressors: continuous B_k (the plug-in estimator of the note's Theorem 6) for the irregular designs; for the grid the exact (aliased)
regressors of Theorem 5 of the paper, and q_a = q_full = q_full_ex (a = 1, the full band is allowed).

Usage: python3 mle_vs_quad.py [reps] [nprocs] [n1,n2,...] ; writes out/sim_nu{nu}_{design}_n{n}.txt (one row per replicate).
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1"); os.environ.setdefault("MKL_NUM_THREADS", "1")
import sys, time
import numpy as np
from multiprocessing import Pool
from scipy.linalg import cholesky, solve_triangular
from common import cov_phi1, design, coeffs, B_cont, band, a_threshold

ALPHA0, ALPHA_B = 4.0, 6.0
NUS = (0.5, 1.5)
KINDS = ('grid', 'jit05', 'strat', 'iid')
COLS = ('mle_true', 'mle_b', 'q_a', 'q_full', 'q_full_ex', 'os_a', 'os_full', 'os_full_ex')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out')


def onestep(t0, qb, n):
    """One Fisher-scoring step in tau for l(tau) = -(n/2) tau - e^{-tau} qb / 2 (information n/2).
    (A step in phi instead of tau would return the range-fixed MLE qb/n exactly, from any start.)"""
    return t0 - 1.0 + np.exp(np.log(qb / n) - t0)


def chol_pair(S0, Sb):
    """Cholesky factors of the true and the working covariance. For near-coincident points (i.i.d. designs, nu = 3/2) the matrices can be
    numerically singular; then the SAME tiny nugget eps (relative 1e-12, increased by 10 until both factorizations succeed) is added to both,
    i.e. the data are simulated with it and the likelihood includes it, so that maximum likelihood remains consistent with the data."""
    eps = 0.0
    for _ in range(9):
        try:
            I = eps * np.eye(len(S0))
            return cholesky(S0 + I, lower=True), cholesky(Sb + I, lower=True), eps
        except np.linalg.LinAlgError:
            eps = 1e-12 * S0[0, 0] if eps == 0 else 10 * eps
    raise np.linalg.LinAlgError("Cholesky failed")


def run_cell(args):
    nu, kind, n, seed, nrep = args
    rng = np.random.default_rng(seed)
    a = 0.95 * a_threshold(kind, nu) if kind != 'grid' else 1.0
    ks_a, ks_f = band(n, a), band(n, 1.0)
    out = np.empty((nrep, len(COLS))); njit = 0
    if kind != 'grid':
        Ba, Bf = B_cont(ks_a, nu, ALPHA_B), B_cont(ks_f, nu, ALPHA_B)
    for r in range(nrep):
        if kind == 'grid' and r > 0:
            pass                                             # fixed design: reuse factorizations
        else:
            t = design(kind, n, rng)
            D = np.abs(t[:, None] - t[None, :])
            Kb = cov_phi1(D, nu, ALPHA_B)
            L0, Lb, eps = chol_pair(cov_phi1(D, nu, ALPHA0), Kb)
            njit += eps > 0
            Cf = coeffs(t, ks_f)
            Bex = (Cf.real * (Kb @ Cf.real)).sum(0) + (Cf.imag * (Kb @ Cf.imag)).sum(0)   # exact design regressors Q_k(b0)
            if kind == 'grid':
                Ba = Bf = Bex
            Ca = coeffs(t, ks_a)
        z = rng.standard_normal(n)
        Y = L0 @ z
        mle_true = np.log(z @ z / n)                          # Y' Sigma0^{-1} Y = z'z, phi0 = 1
        w = solve_triangular(Lb, Y, lower=True)
        qb = w @ w
        mle_b = np.log(qb / n)
        Xa, Xf = Y @ Ca, Y @ Cf
        q_a = np.log(np.mean(np.abs(Xa) ** 2 / Ba))
        q_full = np.log(np.mean(np.abs(Xf) ** 2 / Bf))
        q_ex = np.log(np.mean(np.abs(Xf) ** 2 / Bex))
        out[r] = (mle_true, mle_b, q_a, q_full, q_ex, onestep(q_a, qb, n), onestep(q_full, qb, n), onestep(q_ex, qb, n))
    return (nu, kind, n), out, njit, len(ks_a), len(ks_f), a


def main():
    reps = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    nprocs = int(sys.argv[2]) if len(sys.argv) > 2 else os.cpu_count()
    ns = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else [100, 200, 400, 800, 1600]
    chunk = 50
    os.makedirs(OUT, exist_ok=True)
    ss = np.random.SeedSequence(20261208)
    tasks = []
    for nu in NUS:
        for kind in KINDS:
            for n in ns:
                # seed depends only on (nu, kind, n, chunk index), so cells can be rerun separately
                for c in range(0, reps, chunk):
                    seed = np.random.SeedSequence([20261208, int(nu * 10), KINDS.index(kind), n, c // chunk])
                    tasks.append((nu, kind, n, seed, min(chunk, reps - c)))
    tasks.sort(key=lambda x: -x[2])                           # largest n first for load balance
    t0 = time.time(); res = {}; meta = {}
    with Pool(nprocs) as pool:
        for key, arr, njit, nka, nkf, a in pool.imap_unordered(run_cell, tasks):
            res.setdefault(key, []).append(arr)
            m = meta.setdefault(key, [0, nka, nkf, a]); m[0] += njit
    for (nu, kind, n), arrs in res.items():
        A = np.vstack(arrs)
        nj, nka, nkf, a = meta[(nu, kind, n)]
        fn = os.path.join(OUT, f"sim_nu{nu}_{kind}_n{n}.txt")
        hdr = (f"nu={nu} design={kind} n={n} alpha0={ALPHA0} alpha_b={ALPHA_B} reps={len(A)} a={a:.4f} #K_a={nka} #K_full={nkf} "
               f"cholesky_jitter_used={nj}\n" + " ".join(COLS))
        np.savetxt(fn, A, fmt="%.8e", header=hdr)
    el = time.time() - t0
    print(f"done: {len(tasks)} tasks, {reps} reps per cell, n = {ns}, {nprocs} processes, {el:.1f} s")
    with open(os.path.join(OUT, 'runtime.txt'), 'a') as fh:
        fh.write(f"reps={reps} n={ns} nprocs={nprocs} wall={el:.1f}s\n")


if __name__ == '__main__':
    main()
