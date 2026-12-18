"""Exact Fisher information with unknown smoothness under scattered designs (d = 1, D = [0,1]).

Model f = exp(tau) (1+w^2)^(-beta), truth tau = 0, beta = beta0; optionally a nugget s2 (noise variance, also a parameter).
Coordinates: centered leading coefficient tau_c = tau - 2 (beta - beta0) L, with L = log n (no noise, the sampling rate n^(1/d))
or L = log N_n = log n / (2 beta0) (with noise), and beta. In these coordinates the score of beta is d_beta log f + 2L.
Reported, for grid, jittered grid and i.i.d. uniform points:
  I_bb / scale      information about beta (scale n without noise, N_n^d = n^(1/(2 beta0)) with noise): should stay bounded
                    away from 0 and infinity (exact order), Proposition S-quorders / S-nlbeta(a);
  I_tt / scale      the same for tau_c;
  corr              normalized cross information of tau_c and beta; min eig of Gamma_n should stay away from 0;
  REML/ML           ratio of the REML (unknown constant mean) and ML informations for beta: should tend to 1 (Proposition S-qureml).
"""
import sys
import numpy as np
from scipy.linalg import cho_factor, cho_solve
sys.path.insert(0, '../design')
from design_info import cov, design


def mats(T, beta0, s2):
    r = np.abs(T[:, 0][:, None] - T[:, 0][None, :])
    S = cov(r, beta0, 1)
    db = 1e-4
    Sb = (cov(r, beta0 + db, 1) - cov(r, beta0 - db, 1))/(2*db)     # derivative of the covariance in beta
    n = len(T)
    Sig = S + s2*np.eye(n)
    return Sig, S, Sb


def infos(T, beta0, s2):
    n = len(T)
    Sig, S, Sb = mats(T, beta0, s2)
    L = np.log(n) if s2 == 0 else np.log(n)/(2*beta0)
    cf = cho_factor(Sig)
    ders = [S, Sb + 2*L*S] + ([np.eye(n)] if s2 > 0 else [])          # tau_c, beta (centered), noise variance
    X = np.ones((n, 1))
    SiX = cho_solve(cf, X)
    P_corr = SiX @ np.linalg.solve(X.T @ SiX, SiX.T)                    # REML: P = Sig^-1 - P_corr
    out = {}
    for name, sub in (('ML', None), ('REML', P_corr)):
        A = [cho_solve(cf, D) - (sub @ D if sub is not None else 0) for D in ders]
        I = np.array([[0.5*np.sum(A[a]*A[b].T) for b in range(len(A))] for a in range(len(A))])
        out[name] = I
    return out


def run(beta0, s2, ns, reps, fh):
    print(f"\n# beta0={beta0}, noise variance={s2}", file=fh, flush=True)
    print(f"{'n':>6} {'design':>7} {'I_bb/sc':>9} {'I_tt/sc':>9} {'corr':>7} {'mineig':>7} {'REML/ML':>8}", file=fh, flush=True)
    for n in ns:
        sc = n if s2 == 0 else n**(1/(2*beta0))
        for kind in ('grid', 'jitter', 'iid'):
            R = 1 if kind == 'grid' else reps
            rows = []
            for _ in range(R):
                T = np.sort(design(kind, n, 1), axis=0)
                o = infos(T, beta0, s2)
                I = o['ML']
                G = I/np.sqrt(np.outer(np.diag(I), np.diag(I)))
                rows.append([I[1, 1]/sc, I[0, 0]/sc, G[0, 1], np.linalg.eigvalsh(G).min(), o['REML'][1, 1]/I[1, 1]])
            v = np.mean(rows, 0)
            print(f"{n:6d} {kind:>7} {v[0]:9.4f} {v[1]:9.4f} {v[2]:7.3f} {v[3]:7.3f} {v[4]:8.4f}", file=fh, flush=True)


if __name__ == '__main__':
    with open('out/info_smoothness.txt', 'w') as fh:
        run(1.0, 0.0, [250, 500, 1000, 2000], 3, fh)
        run(1.5, 0.0, [250, 500, 1000, 2000], 3, fh)
        run(1.0, 0.1, [250, 500, 1000, 2000], 3, fh)
