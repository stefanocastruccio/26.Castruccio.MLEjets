"""Helpers for the irregular-design comparison of maximum likelihood with the quadrature (tapered quadratic) estimator, d = 1.

Taper, designs and quadrature coefficients are copied from the verification code (common.py, designs1d.py) of an unreleased
working note on irregular designs that accompanies Castruccio (2026, arXiv:2612.10006) (functions chi1, design, coeffs 'm0' with
weights 1/n), so that the estimator is the one of Theorem 6 ("Coupling") of that note.

Conventions: K(x) = int e^{i w x} f(w) dw; Matern covariance sigma^2 M_nu(alpha r), phi = sigma^2 alpha^{2 nu}; tau = log phi (truth 0).
Localized coefficients X_k = n^{-1} sum_t chi(t) e^{-i k t} Y(t), k = 2 pi j (L = 1).
"""
import numpy as np


# ---------------------------------------------------------------- taper (note: C^infty plateau on [1/8,7/8], ramps of width 1/4)
def _psi(x):
    out = np.zeros_like(x, dtype=float)
    m = x > 0
    out[m] = np.exp(-1.0 / x[m])
    return out


def _step(x):
    a, b = _psi(x), _psi(1.0 - x)
    return a / (a + b)


A0, A1, RAMP = 0.125, 0.875, 0.25


def chi1(t):
    t = np.asarray(t, dtype=float)
    return _step((t - A0) / RAMP) * _step((A1 - t) / RAMP)


def gl(a, b, m, p=20):
    """Composite Gauss-Legendre rule with about m nodes (m/p panels of p nodes; numpy's leggauss is O(m^2) memory for large m)."""
    x, w = np.polynomial.legendre.leggauss(p)
    e = np.linspace(a, b, max(1, m // p) + 1)
    c, r = 0.5 * (e[1:] + e[:-1]), 0.5 * (e[1:] - e[:-1])
    return (c[:, None] + r[:, None] * x).ravel(), (r[:, None] * w).ravel()


def kappa_chi():
    x, w = gl(A0, A1, 4000)
    c2, c4 = np.sum(w * chi1(x) ** 2), np.sum(w * chi1(x) ** 4)
    return c4 / c2 ** 2


# ---------------------------------------------------------------- Matern (half-integer smoothness only)
def matern_corr(r, nu):
    if nu == 0.5:
        return np.exp(-r)
    if nu == 1.5:
        return (1.0 + r) * np.exp(-r)
    raise ValueError(nu)


def cov_phi1(r, nu, alpha):
    """Matern covariance with phi = sigma^2 alpha^{2nu} = 1, inverse range alpha."""
    return alpha ** (-2 * nu) * matern_corr(alpha * r, nu)


# ---------------------------------------------------------------- designs on [0,1] (note, designs1d.py)
def design(kind, n, rng):
    j = np.arange(n)
    if kind == 'grid':
        return (j + 0.5) / n
    if kind == 'jit05':                      # jittered grid, tau = 1/2
        return (j + 0.5 + 0.5 * (rng.random(n) - 0.5)) / n
    if kind == 'strat':                      # stratified = full jitter, tau = 1
        return (j + rng.random(n)) / n
    if kind == 'iid':
        return np.sort(rng.random(n))
    raise ValueError(kind)


def coeffs(t, ks):
    """C[t,k] with X_k = sum_t C[t,k] Y(t): quadrature weights 1/n (Monte Carlo = cell volume), no prewhitening."""
    return (chi1(t) / len(t))[:, None] * np.exp(-1j * np.outer(t, ks))


# ---------------------------------------------------------------- continuous regressors B_k = int b0 |chi_hat(w-k)|^2 dw
_xa, _wa = gl(0.0, 0.75, 20000)
_xs, _ws = gl(A0, A1, 2000)
_cs = _ws * chi1(_xs)
_A = np.array([_cs @ chi1(_xs + x) for x in _xa])     # autocorrelation of the taper


def B_cont(ks, nu, alpha_b):
    """B_k for the basis b0 = spectral density of the Matern with phi = 1 and inverse range alpha_b (spatial-domain quadrature)."""
    out = np.empty(len(ks))
    cb = _wa * cov_phi1(_xa, nu, alpha_b) * _A
    for i in range(0, len(ks), 256):
        out[i:i + 256] = 2 * cb @ np.cos(np.outer(_xa, ks[i:i + 256]))
    return out


# ---------------------------------------------------------------- bands
def a_threshold(kind, nu):
    """Exponent thresholds of the note (Corollaries 'i.i.d. designs' and 'Stratified designs'), d = 1, beta = nu + 1/2.
    The jittered grid (tau = 1/2) has no proved threshold; we use the stratified one (its leakage is of the stratified type, note Table 1).
    For the grid the whole band N = c/h is covered by Theorem 5 of the paper (aliased regressors): returns 1."""
    beta, d = nu + 0.5, 1
    if kind == 'grid':
        return 1.0
    if kind == 'iid':
        return d / (2 * beta + d / 2)
    s = min(2 * beta - d, 2)
    return min((d + 2) / (2 * beta + 2 + d / 2), (d + s) / (2 * beta + d / 2))


def band(n, a):
    """Frequencies k = 2 pi j, 2 <= j <= max(3, floor(n^a / 4)), i.e. N = (pi/2) h^{-a} with h = 1/n (the note's convention;
    a = 1 is the full band j <= n/4)."""
    jmax = max(3, int(np.floor(n ** a / 4 + 1e-9)))
    return 2 * np.pi * np.arange(2, jmax + 1)
