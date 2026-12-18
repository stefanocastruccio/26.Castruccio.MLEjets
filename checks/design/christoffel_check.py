"""Check of the design-free density bound (an unreleased working note on designs, Lemma 2) in d = 1, D = [0,1].

For a design T with covariance matrix Sigma, the Christoffel function is k_T(w) = e(w)* Sigma^-1 e(w), e(w) = (exp(i w t))_t,
and mu_T = k_T f dw has total mass n. Lemma 2: k_T(w) f(w) <= (1+eps)|D|/(2 pi) for |w| >= rho(eps), for every T in D.
Here f = (1+w^2)^-1 (exponential covariance pi e^-|t|). Reports, for each design, the total mass (should be n) and the maximum of
k_T f over |w| >= rho for several rho. The window is |w| <= 60 pi n; mass missing from it sits at higher frequencies, to compare with |D|/(2 pi) = 0.1592.
"""
import numpy as np
from scipy.linalg import cho_factor, cho_solve
rng = np.random.default_rng(7)
n = 400
designs = {"grid": (np.arange(n) + 0.5)/n, "jitter": (np.arange(n) + rng.random(n))/n, "iid": np.sort(rng.random(n))}
W = np.linspace(-60*np.pi*n, 60*np.pi*n, 2_400_001)
f = 1/(1 + W**2)
print(f"n = {n}; |D|/(2 pi) = {1/(2*np.pi):.4f}")
for name, t in designs.items():
    S = np.pi*np.exp(-np.abs(t[:, None] - t[None, :]))
    cf = cho_factor(S)
    k = np.empty_like(W)
    for i in range(0, W.size, 20000):
        w = W[i:i+20000]
        E = np.exp(1j*np.outer(t, w))
        k[i:i+20000] = np.real(np.sum(np.conj(E)*cho_solve(cf, E), 0))
    g = k*f
    mass = np.trapezoid(g, W)
    out = [f"{name:>6}: mass in window {mass:8.2f}"]
    for rho in (1, 10, 100, np.pi*n/2):
        out.append(f"max_|w|>={rho:g}: {g[np.abs(W) >= rho].max():.4f}")
    out.append(f"max overall {g.max():.4f}")
    print("  ".join(out), flush=True)
