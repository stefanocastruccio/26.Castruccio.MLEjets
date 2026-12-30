"""Periodic designs (d = 1, D = [0,1]): exact information against the multivariate Whittle information.

A periodic design has p points per period cell of length H = p h (h = 1/n), at offsets h*x_r, x_r in [0,p). Its observations are a p-variate
stationary process on the lattice H Z, with matrix spectral density G(w)_{rs} = sum_q f(w_q) exp(i w_q h (x_r - x_s)), w_q = w + 2 pi q / H,
and the multivariate Whittle information is J_ab = |D|/(2 (2pi)) int_{-pi/H}^{pi/H} tr(G^-1 dG_a G^-1 dG_b) dw. For p = 1 this is the grid formula.
Model: f = mu0 (1+w^2)^-1 + mu1 (1+w^2)^(-1-g/2) at mu0 = 1, mu1 = 0 (g = gamma = 1/4: intermediate order). Reported: raw I11 and efficient
I11 (after the leading coefficient).
Part 1: exact vs Whittle for several periodic designs. Part 2: the best two-point pattern, asymptotic constant n^{-1/2} J_eff as a function
of the offset. Part 3: random designs as limits of periodizations with p random offsets (compare with out/design_d1.txt, i.i.d. rows).
"""
import sys
import numpy as np
from design_info import info

def _nodes(H, k=16):
    """Composite Gauss-Legendre nodes and weights on [0, pi/H], with geometric panels refined near 0 (the integrand varies on an O(1)
    scale there, while the cell has length of order n)."""
    top = np.pi/H; edges = [0.0, 0.25, 0.5, 1.0]
    while edges[-1]*1.5 < top:
        edges.append(edges[-1]*1.5)
    edges.append(top)
    x, w = np.polynomial.legendre.leggauss(k)
    X, Wt = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        X.append((b-a)/2*x + (a+b)/2); Wt.append((b-a)/2*w)
    return np.concatenate(X), np.concatenate(Wt)

def mv_whittle(offsets, n, g, Q=20000, nw=None):
    """Multivariate Whittle information (raw I11, efficient I11). The integrand at -w is the complex conjugate of that at w, so the
    integral over the cell is twice that over [0, pi/H]."""
    p = len(offsets); h = 1.0/n; H = p*h
    t = h*np.asarray(offsets, float)
    om_all, wt_all = _nodes(H)
    q = np.arange(-Q, Q+1)
    I = np.zeros((2, 2))
    for om, wt in zip(om_all, wt_all):
        wq = om + 2*np.pi*q/H
        f = 1/(1+wq**2); b1 = (1+wq**2)**(-1-g/2)
        E = np.exp(1j*np.outer(t, wq))
        G = (E*f) @ E.conj().T; M1 = (E*b1) @ E.conj().T
        Gi = np.linalg.inv(G); A = [np.eye(p), Gi @ M1]
        for a in range(2):
            for b in range(2):
                I[a, b] += wt*np.real(np.trace(A[a] @ A[b]))
    I *= 2/(2*2*np.pi)
    return I[1, 1], I[1, 1] - I[0, 1]**2/I[0, 0]

def periodic_design(offsets, n):
    p = len(offsets)
    return np.sort(np.concatenate([(np.asarray(offsets) + p*m)/n for m in range(n//p)]))[:, None]

if __name__ == "__main__":
    g = 0.25; rng = np.random.default_rng(5)
    part = sys.argv[1]
    if part == "1":
        pats = {"grid (p=1)": [0.5], "grid as two-point pattern": [0.5, 1.5], "p=2, offsets 0.2,0.8": [0.2, 0.8],
                "p=4 random": list(np.sort(rng.random(4))*4)}
        print("design                         n     exact I11  Whittle I11   exact Ieff  Whittle Ieff")
        for name, off in pats.items():
            for n in (1000, 2000):
                ex = info(periodic_design(off, n), 1.0, g, 1)
                wh = mv_whittle(off, n, g)
                print(f"{name:28s} {n:5d} {ex[0]:11.3f} {wh[0]:11.3f} {ex[1]:12.3f} {wh[1]:12.3f}", flush=True)
    elif part == "2":
        n = 20000
        print("two-point pattern {0, delta*2}: n^-1/2 * (raw, efficient) Whittle information, n = 20000 (grid: delta = 0.5)")
        for delta in (0.05, 0.1, 0.2, 0.3, 0.4, 0.5):
            r, e = mv_whittle([0.0, 2*delta], n, g)
            print(f"delta={delta:4.2f}  raw {r/np.sqrt(n):.4f}  eff {e/np.sqrt(n):.4f}", flush=True)
    else:
        n = 1000
        print("random offsets, p per cell, n = 1000: mean (sd over 6 draws) of raw and efficient Whittle information")
        for p in (8, 16, 32, 64):
            v = np.array([mv_whittle(np.sort(rng.random(p))*p, n, g, Q=4000) for _ in range(6)])
            print(f"p={p:3d}  raw {v[:,0].mean():.3f} ({v[:,0].std():.3f})  eff {v[:,1].mean():.3f} ({v[:,1].std():.3f})", flush=True)
