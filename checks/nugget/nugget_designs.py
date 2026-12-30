"""Measurement error and the design (d = 1, D = [0,1]): exact information for grid, jittered grid and i.i.d. uniform points, with a nugget
s2 = 0.1, against the design-free Whittle prediction J = |D|/(2 (2pi)) int_R d_a g d_b g / g^2, g = f + s2 |D| / (2 pi n) (no folding).
Model f = mu0 (1+w^2)^-1 + mu1 (1+w^2)^(-1-g/2) at mu0 = 1, mu1 = 0; coordinates (log mu0, mu1, s2). Reported: tau, mu1 raw, mu1 efficient
(after tau and s2), for g = 1/4 (intermediate order) and g = 1/2 (boundary order)."""
import numpy as np, sys
from scipy.integrate import quad
from scipy.linalg import cho_factor, cho_solve
sys.path.insert(0, '../design'); from design_info import cov, design
rng = np.random.default_rng(3)
def exact(T, g, s2):
    r = np.abs(T[:, 0][:, None]-T[:, 0][None]); n = len(T)
    S0 = cov(r, 1.0, 1); S1 = cov(r, 1.0+g/2, 1); cf = cho_factor(S0+s2*np.eye(n))
    A = [cho_solve(cf, X) for X in (S0, S1, np.eye(n))]
    I = np.array([[0.5*np.sum(A[a]*A[b].T) for b in range(3)] for a in range(3)])
    return I
def whittle(n, g, s2):
    c = s2/(2*np.pi*n); f = lambda w: 1/(1+w*w); b = lambda w: (1+w*w)**(-1-g/2)
    d = [f, b, lambda w: 1/(2*np.pi*n)]
    I = np.zeros((3, 3))
    for i in range(3):
        for j in range(i, 3):
            v = 2*quad(lambda w: d[i](w)*d[j](w)/(f(w)+c)**2, 0, np.pi*n, limit=500, points=[1, 10, 100])[0]/(4*np.pi)
            I[i, j] = I[j, i] = v
    return I
def summ(I):
    eff = I[1, 1]-I[1, [0, 2]] @ np.linalg.solve(I[np.ix_([0, 2], [0, 2])], I[[0, 2], 1])
    return I[0, 0], I[1, 1], eff
if __name__ == "__main__":
    s2 = 0.1
    for g in (0.25, 0.5):
        print(f"gamma={g}: (tau, mu1, mu1_eff)")
        for n in (500, 1000, 2000):
            out = {"Whittle": summ(whittle(n, g, s2))}
            for kind in ("grid", "jitter", "iid"):
                out[kind] = np.mean([summ(exact(design(kind, n, 1), g, s2)) for _ in range(1 if kind == "grid" else 3)], 0)
            print(f" n={n}: " + "  ".join(f"{k} {v[0]:.2f}/{v[1]:.3f}/{v[2]:.3f}" for k, v in out.items()), flush=True)
