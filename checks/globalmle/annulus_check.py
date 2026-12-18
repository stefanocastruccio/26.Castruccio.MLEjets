"""Band condition for the global MLE with unknown smoothness (Supplement, Example ex:globalmatern).

On the annulus pi/4 <= |w| <= pi/2 we evaluate
    g(b, w) = r * d/dr d/db log Psi_b(w),   Psi_b(w) = sum_{q in Z^d} |w + 2 pi q|^(-2b),   r = |w|,
and report its maximum over radii and directions, for b - d/2 in a grid from 0.005 to 10.
The term q = 0 alone gives exactly -2.

d = 1: exact, through the Hurwitz zeta function, Psi_b(w) = (2 pi)^(-2b) {zeta(2b, w/2pi) + zeta(2b, 1 - w/2pi)}.
d >= 2: the lattice sum over |q|_inf <= Q plus the remaining tail replaced by its integral,
    sum_{|q|_inf > Q} |2 pi q|^(-2b) ~ (2 pi)^(-2b) int_{S^{d-1}} ((Q + 1/2)/|theta|_inf)^(d - 2b) / (2b - d) dtheta,
whose dependence on w is of relative order Q^(-2) and is neglected. Near b = d/2 the tail is most of Psi_b,
so the truncation without it (used in an earlier version) is badly biased. Each d is run at two truncations Q
to show that the reported maxima do not depend on Q.
Derivatives are central differences (step 1e-4 in b and in r).
"""
import itertools
import numpy as np
from math import gamma, pi
from scipy.special import zeta

rng = np.random.default_rng(0)
EPS = 1e-4
OFFS = [0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 3.0, 6.0, 10.0]
RADII = np.linspace(pi/4, pi/2, 9)


def logpsi_d1(w, b):
    x = w/(2*pi)
    return -2*b*np.log(2*pi) + np.log(zeta(2*b, x) + zeta(2*b, 1 - x))


def make_tail(d, Q, nmc=400000):
    th = rng.standard_normal((nmc, d)); th /= np.linalg.norm(th, axis=1, keepdims=True)
    tinf = np.abs(th).max(1); area = 2*pi**(d/2)/gamma(d/2); A = Q + 0.5
    return lambda b: (2*pi)**(-2*b)*area*np.mean((A/tinf)**(d - 2*b))/(2*b - d)


def logpsi_lattice(W, b, qs, tail):
    r2 = ((W[:, None, :] + qs[None])**2).sum(-1)
    return np.log((r2**(-b)).sum(1) + tail(b))


def g_values(logpsi, dirs, b):
    out = []
    for r in RADII:
        def G(rr):
            return (logpsi(dirs*rr, b + EPS) - logpsi(dirs*rr, b - EPS))/(2*EPS)
        out.append(r*(G(r + EPS) - G(r - EPS))/(2*EPS))
    return np.max(out)


def run():
    print("d=1 (exact, Hurwitz zeta)")
    dirs = np.array([[1.0]])
    row = []
    for o in OFFS:
        b = 0.5 + o
        row.append(g_values(lambda W, bb: logpsi_d1(W[:, 0], bb), dirs, b))
    print("  b-d/2: " + " ".join(f"{o:7g}" for o in OFFS))
    print("  max g: " + " ".join(f"{v:7.3f}" for v in row))
    for d, Qs in [(2, (20, 40)), (3, (8, 12)), (4, (5, 7)), (5, (3, 4)), (6, (2, 3))]:
        dirs = rng.standard_normal((60, d)); dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        axes = np.vstack([np.eye(d)[0], np.ones(d)/np.sqrt(d)])
        dirs = np.vstack([dirs, axes])
        print(f"d={d}")
        print("  b-d/2:       " + " ".join(f"{o:7g}" for o in OFFS))
        for Q in Qs:
            qs = 2*pi*np.array(list(itertools.product(range(-Q, Q + 1), repeat=d)), dtype=float)
            tail = make_tail(d, Q)
            row = [g_values(lambda W, bb: logpsi_lattice(W, bb, qs, tail), dirs, d/2 + o) for o in OFFS]
            print(f"  max g (Q={Q:2d}): " + " ".join(f"{v:7.3f}" for v in row), flush=True)


if __name__ == "__main__":
    run()
