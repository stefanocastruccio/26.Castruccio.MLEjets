"""Scaling limit of the periodic-design information (d = 1). For a pattern of p points x_r in [0, p) with period p (unit density),
kappa = |D|^{2g/d} / (2 (2pi)^d) * int_{C} tr( (G^-1 M)^2 ) dw over the Voronoi cell C = [-pi/p, pi/p) of the dual lattice (2pi/p) Z, with
G(w)_{rs} = sum_q |w_q|^{-2 beta} e^{i w_q (x_r - x_s)}, M the same with |w_q|^{-2 beta - g}, w_q = w + 2 pi q / p (beta = 1, g = gamma = 1/4,
|D| = 1). The efficient constant uses M_tau = G. Reported: raw and efficient constants (the limits of n^{-1/2} J^per).
"""
import numpy as np, sys
def nodes(top, k=16):
    e = [0.0, 1e-4]
    while e[-1]*2 < top: e.append(e[-1]*2)
    e.append(top); x, w = np.polynomial.legendre.leggauss(k); X, W = [], []
    for a, b in zip(e[:-1], e[1:]): X.append((b-a)/2*x+(a+b)/2); W.append((b-a)/2*w)
    return np.concatenate(X), np.concatenate(W)

def kappa(x, beta=1.0, g=0.25, Q=200000):
    x = np.asarray(x, float); p = len(x); q = np.arange(-Q, Q+1)
    W, Wt = nodes(np.pi/p); I = np.zeros((2, 2))
    for w, wt in zip(W, Wt):
        wq = w + 2*np.pi*q/p; a = np.abs(wq)
        E = np.exp(1j*np.outer(x, wq)); G = (E*a**(-2*beta)) @ E.conj().T; M = (E*a**(-2*beta-g)) @ E.conj().T
        A = [np.eye(p), np.linalg.solve(G, M)]
        for i in range(2):
            for j in range(2): I[i, j] += wt*np.real(np.trace(A[i] @ A[j]))
    I *= 2/(2*2*np.pi)
    return I[1, 1], I[1, 1]-I[0, 1]**2/I[0, 0]

if __name__ == "__main__":
    print("grid:", [round(v, 4) for v in kappa([0.5])])
    print("two-point delta=0.05:", [round(v, 4) for v in kappa([0.0, 0.1])])
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    for p in (8, 16, 32, 64):
        v = np.array([kappa(np.sort(rng.random(p))*p, Q=40000) for _ in range(12)])
        print(f"random p={p:3d}: raw {v[:,0].mean():.4f} (se {v[:,0].std()/np.sqrt(12):.4f})  eff {v[:,1].mean():.4f} (se {v[:,1].std()/np.sqrt(12):.4f})", flush=True)
