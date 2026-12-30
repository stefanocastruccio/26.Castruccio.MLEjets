# A3 numerical check (d=1): jet scores vs the log-likelihood ratio of a nuisance change.
# Model f = e^tau (a + w^2)^{-beta}; jet coordinates (tau_c, beta) [centered], nuisance a = alpha^2 (range), not microergodic in d=1.
# Under P0 = (tau0=0, beta0=1, a0=1), compare with the nuisance value a1 = 4.
# Reports, as n grows: corr(score_a, L_h) for a in {tau_c, beta_c} (should -> 0); Var L_h (should converge: equivalent laws);
# and score stability: || Delta (W_eta - B_0) ||_HS for the beta score (should -> 0).
import numpy as np
from scipy.special import kv, gamma
from scipy.linalg import cho_factor, cho_solve, toeplitz, solve_triangular, cholesky
beta0, a0, a1 = 1.0, 1.0, 4.0
def Kp(x, p):
    x = np.abs(x); out = np.empty_like(x); z = x == 0
    out[z] = np.sqrt(np.pi) * gamma(p - 0.5) / gamma(p)
    xx = x[~z]; out[~z] = 2 * np.sqrt(np.pi) / gamma(p) * (xx / 2) ** (p - 0.5) * kv(p - 0.5, xx)
    return out
def K(x, a, b):  # int e^{iwx}(a+w^2)^{-b} dw
    return a ** (0.5 - b) * Kp(np.sqrt(a) * x, b)
def dKb(x, a, b, e=1e-5): return (K(x, a, b + e) - K(x, a, b - e)) / (2 * e)
for n in (250, 500, 1000, 2000, 4000):
    h = 1 / n; lag = np.arange(n) * h; Lh = np.log(1 / h)
    S0 = toeplitz(K(lag, a0, beta0)); S1 = toeplitz(K(lag, a1, beta0))
    dB0 = toeplitz(dKb(lag, a0, beta0)) + 2 * Lh * S0      # centered beta derivative at a0
    dB1 = toeplitz(dKb(lag, a1, beta0)) + 2 * Lh * S1      # ... at a1
    L = cholesky(S0, lower=True); c1 = cho_factor(S1)
    S1iS0 = cho_solve(c1, S0)                               # Sigma1^{-1} Sigma0
    trN = n - np.trace(S1iS0); trN2 = n - 2 * np.trace(S1iS0) + np.sum(S1iS0 * S1iS0.T)
    varL = 0.5 * trN2                                       # Var of the quadratic part of L_h under P0
    # tau_c score: (1/2)(Z'Z - n);  cov with (1/2)Z'NZ is (1/2) tr N; Var = n/2
    corr_tau = 0.5 * trN / np.sqrt(0.5 * n * varL)
    # beta_c score: B0 = L^{-1} dB0 L^{-T};  cov = (1/2) tr(B0 N) = (1/2)[tr(S0^{-1}dB0) - tr(S1^{-1}dB0)]
    c0 = cho_factor(S0); A0 = cho_solve(c0, dB0); trB0 = np.trace(A0); trB0sq = np.sum(A0 * A0.T)
    trB0N = trB0 - np.trace(cho_solve(c1, dB0))
    corr_beta = 0.5 * trB0N / np.sqrt(0.5 * trB0sq * varL)
    # score stability for beta: W = L' S1^{-1} dB1 S1^{-1} L vs B0 = L^{-1} dB0 L^{-T}; Delta_beta = (I_bb)^{-1/2}, I_bb = trB0sq/2
    M = cho_solve(c1, dB1 @ cho_solve(c1, L)); W = L.T @ M
    B0 = solve_triangular(L, solve_triangular(L, dB0, lower=True).T, lower=True).T
    D = W - B0; stab = np.sqrt(np.sum(D * D.T) / (trB0sq / 2))
    print(f"n={n:5d}  corr(tau_c score, L)={corr_tau:+.4f}  corr(beta_c score, L)={corr_beta:+.4f}"
          f"  Var(L quad part)={varL:.4f}  ||Delta(W-B0)||_HS={stab:.4f}", flush=True)
