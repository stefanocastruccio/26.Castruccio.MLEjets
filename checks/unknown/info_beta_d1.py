# A2 numerical check (d=1): exact grid Fisher information vs folded Whittle information
# in CENTERED coordinates (tau_c, theta, beta), with unknown smoothness beta.
# Model: f = e^tau [ (1+w^2)^{-beta} + theta (1+w^2)^{-beta-g/2} ],  tau_c = tau - 2(beta-beta0) log(1/h).
# d*f/d beta = -log(1+w^2) f exactly; the centered beta-score is (2 log(1/h) - log(1+w^2)).
# Usage: python3 info_beta_d1.py [g]   (g = relative order of the jet coefficient; g=0.5 is the boundary d/2)
import numpy as np, sys
from scipy.special import kv, gamma
from scipy.linalg import cho_factor, cho_solve, toeplitz
beta0, theta0 = 1.0, 1.0
g = float(sys.argv[1]) if len(sys.argv) > 1 else 0.5
def K(x, p):  # int e^{iwx}(1+w^2)^{-p} dw
    x = np.abs(x); out = np.empty_like(x); z = x == 0
    out[z] = np.sqrt(np.pi) * gamma(p - 0.5) / gamma(p)
    xx = x[~z]; out[~z] = 2 * np.sqrt(np.pi) / gamma(p) * (xx / 2) ** (p - 0.5) * kv(p - 0.5, xx)
    return out
def dK(x, p, e=1e-5):  # int e^{iwx} (-log(1+w^2)) (1+w^2)^{-p} dw = d/dp K
    return (K(x, p + e) - K(x, p - e)) / (2 * e)
def exact(n):
    h = 1 / n; lag = np.arange(n) * h; L = np.log(1 / h)
    k0, k1 = K(lag, beta0), K(lag, beta0 + g / 2)
    d0, d1 = dK(lag, beta0), dK(lag, beta0 + g / 2)
    S = toeplitz(k0 + theta0 * k1)
    dS = [S, toeplitz(k1), toeplitz(d0 + theta0 * d1) + 2 * L * S]   # tau_c, theta, beta_c
    c = cho_factor(S); A = [cho_solve(c, M) for M in dS]
    return np.array([[0.5 * np.sum(A[i] * A[j].T) for j in range(3)] for i in range(3)])
def whittle(n, P=20000, nodes=6000):
    h = 1 / n; L = np.log(1 / h)
    # Gauss-Legendre on [0,10] and [10,pi/h]; integrand is even in w
    xs, ws = [], []
    for a, b, m in ((0, 10, 400), (10, np.pi / h, nodes)):
        x, w = np.polynomial.legendre.leggauss(m); xs.append((x + 1) / 2 * (b - a) + a); ws.append(w * (b - a) / 2)
    w = np.concatenate(xs); wq = np.concatenate(ws)
    F = np.zeros_like(w); B1 = np.zeros_like(w); Bb = np.zeros_like(w)
    q = np.arange(-P, P + 1)[:, None]
    for ch in np.array_split(np.arange(len(w)), 60):
        u = w[ch][None, :] + 2 * np.pi * q / h; l = np.log1p(u * u)
        b0 = (1 + u * u) ** -beta0; b1 = (1 + u * u) ** (-beta0 - g / 2); f = b0 + theta0 * b1
        F[ch] = f.sum(0); B1[ch] = b1.sum(0); Bb[ch] = ((2 * L - l) * f).sum(0)
    # tail |q|>P (both signs): sum ~ 2 int_{P+1/2}^inf phi(2 pi t/h) dt, with |u|~2 pi t/h
    t = np.linspace(P + 0.5, 200 * P, 400001); dt = t[1] - t[0]; U = 2 * np.pi * t / h
    tb0 = U ** (-2 * beta0); tb1 = U ** (-2 * beta0 - g); tf = tb0 + theta0 * tb1
    F += 2 * np.sum(tf) * dt; B1 += 2 * np.sum(tb1) * dt; Bb += 2 * np.sum((2 * L - 2 * np.log(U)) * tf) * dt
    s = [np.ones_like(w), B1 / F, Bb / F]
    return np.array([[2 * np.sum(wq * s[i] * s[j]) / (2 * 2 * np.pi) for j in range(3)] for i in range(3)])  # |D|=1
print(f"g={g}  coordinates (tau_c, theta, beta_c)")
for n in (250, 500, 1000, 2000, 4000):
    I, J = exact(n), whittle(n); D = np.diag(1 / np.sqrt(np.diag(J)))
    E = D @ (I - J) @ D; G = D @ J @ D
    print(f"n={n:5d} I/J diag={np.round(np.diag(I)/np.diag(J),4)}  max|Delta(I-J)Delta|={np.abs(E).max():.4f}"
          f"  DJD offdiag (tc,th),(tc,b),(th,b)=({G[0,1]:.3f},{G[0,2]:.3f},{G[1,2]:.3f})"
          f"  DID offdiag=({(D@I@D)[0,1]:.3f},{(D@I@D)[0,2]:.3f},{(D@I@D)[1,2]:.3f})", flush=True)
