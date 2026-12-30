# rho0 = Gamma_{tau_c,beta} = int Lam0 / sqrt((2pi)^d int Lam0^2) over [-pi,pi)^d, d=4, beta=nu+2 (nu=1/2); Monte Carlo with folding.
# Lam0(w) = sum_q (-2 log|w+2pi q|) |w+2pi q|^{-2beta} / sum_q |w+2pi q|^{-2beta}.
# The aliasing series is summed over |q|_inf <= Q and the remaining tail |q|_inf > Q is replaced by its integral,
#   sum_{|q|_inf>Q} F(|2pi q|) ~ (2pi)^{-d} int_{S^{d-1}} int_{r > 2pi(Q+1/2)/|theta|_inf} F(r) r^{d-1} dr dtheta,
# with F(r) = r^{-2beta} (denominator) and F(r) = -2 log r r^{-2beta} (numerator); for d=4, beta=5/2 the radial integrals are
#   int_R^inf r^{-2} dr = 1/R,  int_R^inf -2 log r r^{-2} dr = -2 (log R + 1)/R.
# The spherical integral is computed by Monte Carlo (fixed seed). The tail's dependence on w (relative order Q^-2) is neglected.
# The first row (Q=2, no tail correction) is the plain truncation used in an earlier version of this script.
# The same frequencies w are used for every row (common random numbers), so differences between rows are much more precise than
# the Monte Carlo standard error of each value, which is printed (batch means, delta method).
# Usage: python3 gamma_tb_d4.py   (a few minutes; output stored in out/gamma_tb_d4.txt)
import numpy as np, itertools
d, beta = 4, 2.5
th = np.random.default_rng(12345).standard_normal((400000, d)); th /= np.linalg.norm(th, axis=1, keepdims=True)
tinf = np.abs(th).max(1); area = 2 * np.pi ** 2          # surface area of S^3

def tail(Q):
    R = 2 * np.pi * (Q + 0.5) / tinf                     # radius at which the ray leaves the cube |x|_inf <= 2pi(Q+1/2)
    T0 = area * np.mean(1 / R) / (2 * np.pi) ** d
    T1 = area * np.mean(-2 * (np.log(R) + 1) / R) / (2 * np.pi) ** d
    return T0, T1

def Lam0(w, qs, T0, T1):
    num = np.zeros(len(w)); den = np.zeros(len(w))
    for q in qs:                                          # loop over lattice points to keep memory small
        r = np.sqrt(np.sum((w + q) ** 2, 1)); p = r ** (-2 * beta)
        num += -2 * np.log(r) * p; den += p
    return (num + T1) / (den + T0)

rng = np.random.default_rng(0)
NB, B = 20, 10000                                          # 20 batches of 10000 frequencies, shared by all rows
W = [rng.uniform(-np.pi, np.pi, (B, d)) for _ in range(NB)]
print(f"d={d}, beta={beta}, {NB*B} Monte Carlo frequencies (shared by all rows)")
for Q, corr in ((2, False), (2, True), (3, True), (4, True)):
    qs = np.array(list(itertools.product(range(-Q, Q + 1), repeat=d))) * 2 * np.pi
    T0, T1 = tail(Q) if corr else (0.0, 0.0)
    m1 = []; m2 = []
    for w in W:
        l = Lam0(w, qs, T0, T1); m1.append(l.mean()); m2.append((l * l).mean())
    m1, m2 = np.array(m1), np.array(m2); a, b = m1.mean(), m2.mean()
    est = a / np.sqrt(b)
    g = m1 / np.sqrt(b) - 0.5 * a * m2 / b ** 1.5        # influence of each batch (delta method)
    se = g.std(ddof=1) / np.sqrt(NB)
    print(f"Q={Q} tail correction={'yes' if corr else 'no '}: rho0 = {est:.4f}  (Monte Carlo s.e. {se:.4f})", flush=True)
