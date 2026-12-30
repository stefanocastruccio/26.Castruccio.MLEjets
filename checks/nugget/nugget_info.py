"""Measurement error on a grid (d = 1, D = [0,1]): exact information against the Whittle information of the noisy folded density.

Data Y(t) + e_t, e_t i.i.d. N(0, s2), on the grid of n points. The folded spectral density of the data is g_h = f_h + s2 (h/2pi), and the
Whittle information is J_ab = |D|/(2(2pi)) int_{C_h} (d_a g_h)(d_b g_h)/g_h^2. Model: f = mu0 (1+w^2)^-1 + mu1 (1+w^2)^(-1-g/2) at mu1 = 0,
mu0 = 1 (beta = 1), coordinates (log mu0, mu1, s2), s2 = 0.1. Predictions: the effective cutoff is N_eff ~ n^{1/(2 beta)}; the information about
log mu0 grows like N_eff ~ n^{1/2} (not n); about the boundary coefficient (g = 1/2) like log N_eff = (1/2) log n; about s2 like n.
"""
import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.special import kv, gamma as G

def cov(r, b):  # covariance of (1+w^2)^-b in d = 1
    nu = b - 0.5; c = np.sqrt(2*np.pi)*2**(1-b)/G(b); out = np.empty_like(r); z = r < 1e-12
    out[z] = 2**(nu-1)*G(nu); out[~z] = r[~z]**nu*kv(nu, r[~z]); return c*out

def exact(n, g, s2):
    t = (np.arange(n)+0.5)/n; r = np.abs(t[:, None]-t[None])
    S0 = cov(r, 1.0); S1 = cov(r, 1.0+g/2); Sig = S0 + s2*np.eye(n)
    cf = cho_factor(Sig); D = [S0, S1, np.eye(n)]; A = [cho_solve(cf, X) for X in D]
    return np.array([[0.5*np.sum(A[a]*A[b].T) for b in range(3)] for a in range(3)])

def whittle(n, g, s2, Q=4000, nw=20001):
    h = 1/n; w = np.linspace(-np.pi/h, np.pi/h, nw, endpoint=False) + np.pi/h/nw; q = np.arange(-Q, Q+1)
    wq = w[:, None] + 2*np.pi*q[None]/h
    fh = (1/(1+wq**2)).sum(1); b1 = ((1+wq**2)**(-1-g/2)).sum(1); gh = fh + s2*h/(2*np.pi)
    d = [fh, b1, np.full_like(fh, h/(2*np.pi))]
    dw = 2*np.pi/h/nw
    return np.array([[np.sum(d[a]*d[b]/gh**2)*dw/(4*np.pi) for b in range(3)] for a in range(3)])

if __name__ == "__main__":
    s2 = 0.1
    for g in (0.5,):
        print(f"gamma = {g}, nugget variance {s2}: diagonal entries (log mu0, mu1, nugget), exact / Whittle")
        for n in (250, 500, 1000, 2000, 4000):
            E = exact(n, g, s2); W = whittle(n, g, s2)
            eff = lambda M: M[1, 1] - M[1, [0, 2]] @ np.linalg.solve(M[np.ix_([0, 2], [0, 2])], M[[0, 2], 1])
            print(f"n={n:5d}  tau {E[0,0]:8.2f} {W[0,0]:8.2f}   mu1 {E[1,1]:6.3f} {W[1,1]:6.3f}   nug {E[2,2]:8.1f} {W[2,2]:8.1f}   "
                  f"mu1_eff {eff(E):6.3f} {eff(W):6.3f}", flush=True)
