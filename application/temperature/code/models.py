"""Model check for the temperature application: several covariance models covered by the theory, fitted to the same days.

Every model has a nugget and a linear mean (REML), with the overall variance sigma^2 profiled. d = 2, km.

Part A (smoothness fixed at nu = 1, the primary analysis of the paper; spectral density ~ c0 |w|^{-4}):
  mat    Matern nu=1:                       R = M_1(a r)
  mix11  two-range Matern mixture, nu=1,1:  R = w M_1(a1 r) + (1-w) M_1(a2 r),   a1 < a2
  mix12  Matern nu=1 plus Matern nu=2:      R = w M_1(a1 r) + (1-w) M_2(a2 r)
  The jet coordinate is log(pi c0) (= log phi for the Matern): mat sigma^2 a^2, mix11 sigma^2 (w a1^2 + (1-w) a2^2),
  mix12 sigma^2 w a1^2 (the nu=2 part does not enter the leading term). Fitted on the nested designs 1/4, 1/2, 1.
Part B (smoothness free, full density):
  matnu  Matern, nu free
  gc     generalised Cauchy R = (1 + (r/a)^delta)^(-lam/delta), delta in (0, 2): smoothness nu = delta/2
Every fit records the REML negative log-likelihood, the number of covariance parameters and the leave-one-out
(universal kriging) log score and CRPS.  Output: one pickle per day in data/raw/run_models/, then summarise_models.py.

Usage (from code/):  python3 models.py one 20240101      (timing)
                     python3 models.py main 24
"""
import os, sys, time, pickle
os.environ['TEMP_REGION'] = 'plains'          # must be set before data is imported (the paper's region)
import numpy as np
from concurrent.futures import ProcessPoolExecutor, as_completed
from scipy.optimize import minimize
from scipy.stats import norm
import data, common as cm
from run2 import ALL_DATES, nested, a

CK = os.path.join(data.RAW, 'run_models')
os.makedirs(CK, exist_ok=True)
LA = cm.LA_B
LG = cm.LG_B
LW = (-6.0, 6.0)               # logit weight
LL = (np.log(0.05), np.log(50.0))   # log lambda (generalised Cauchy)
DL = (0.05, 1.98)              # delta
NU = cm.NU_B


def _sig(t):
    return 1 / (1 + np.exp(-t))


def R_of(model, p, Dm):
    if model == 'mat':
        return cm.matern_corr(np.exp(p[0]) * Dm, 1.0)
    if model == 'mix11':
        w = _sig(p[2])
        return w * cm.matern_corr(np.exp(p[0]) * Dm, 1.0) + (1 - w) * cm.matern_corr(np.exp(p[0] + np.exp(p[1])) * Dm, 1.0)
    if model == 'mix12':
        w = _sig(p[2])
        return w * cm.matern_corr(np.exp(p[0]) * Dm, 1.0) + (1 - w) * cm.matern_corr(np.exp(p[1]) * Dm, 2.0)
    if model == 'matnu':
        return cm.matern_corr(np.exp(p[0]) * Dm, p[1])
    if model == 'gc':
        dl, lam = p[1], np.exp(p[2])
        return (1 + (np.exp(p[0]) * Dm) ** dl) ** (-lam / dl)
    raise ValueError(model)


# parameter vector: all models end with lg (log nugget ratio)
BOUNDS = dict(mat=[LA], mix11=[LA, (np.log(0.05), np.log(8.0)), LW], mix12=[LA, LA, LW], matnu=[LA, NU], gc=[LA, DL, LL])


def jet(model, p, ls2):
    """log(pi c0) at smoothness nu = 1 (Part A); smoothness for Part B."""
    if model == 'mat':
        return ls2 + 2 * p[0]
    if model == 'mix11':
        w = _sig(p[2]); a1, a2 = np.exp(p[0]), np.exp(p[0] + np.exp(p[1]))
        return ls2 + np.log(w * a1 ** 2 + (1 - w) * a2 ** 2)
    if model == 'mix12':
        return ls2 + np.log(_sig(p[2])) + 2 * p[0]
    if model == 'matnu':
        return p[1]
    if model == 'gc':
        return p[1] / 2


def rng_km(model, p):
    """Practical range (km) of the dominant component, for reporting how much the nuisance differs between models."""
    if model in ('mat', 'matnu', 'mix12'):
        return 1 / np.exp(p[0])
    if model == 'mix11':
        w = _sig(p[2]); return 1 / np.exp(p[0]) if w >= 0.5 else 1 / np.exp(p[0] + np.exp(p[1]))
    if model == 'gc':
        return 1 / np.exp(p[0])


def nll(model, p, z, X, Dm):
    R = R_of(model, p[:-1], Dm)
    R[np.diag_indices_from(R)] += np.exp(p[-1])
    return cm._reml(z, X, R)


def loo(model, p, s2, z, X, Dm):
    """Leave-one-out universal kriging: mean error and variance from P = S^-1 - S^-1 X (X'S^-1X)^-1 X'S^-1."""
    R = R_of(model, p[:-1], Dm)
    R[np.diag_indices_from(R)] += np.exp(p[-1])
    S = s2 * R
    Si = np.linalg.inv(S)
    SiX = Si @ X
    P = Si - SiX @ np.linalg.solve(X.T @ SiX, SiX.T)
    d = np.diag(P)
    e = (P @ z) / d
    sd = 1 / np.sqrt(d)
    u = e / sd
    logs = float(np.mean(norm.logpdf(u) - np.log(sd)))
    crps = float(np.mean(sd * (u * (2 * norm.cdf(u) - 1) + 2 * norm.pdf(u) - 1 / np.sqrt(np.pi))))
    return logs, crps, float(np.mean(e ** 2))


def starts(model, mat_fit):
    if model == 'mat':
        return [(np.log(1 / 200), np.log(0.3)), (np.log(1 / 50), np.log(0.05)), (np.log(1 / 1000), np.log(0.01))]
    la, lg = mat_fit['la'], mat_fit['lg']
    if model == 'mix11':
        return [(la - 1.0, np.log(1.5), 0.0, lg), (la, np.log(2.5), 1.5, lg), (la - 2.0, np.log(3.0), -1.0, lg)]
    if model == 'mix12':
        return [(la, la, 1.5, lg), (la, la - 1.0, 0.0, lg), (la + 0.5, la - 1.5, -1.0, lg)]
    if model == 'matnu':
        return [(la, 1.0, lg), (la, 0.6, lg), (la - 0.5, 1.5, lg)]
    if model == 'gc':
        return [(la, 1.8, np.log(1.0), lg), (la, 1.5, np.log(3.0), lg), (la - 1.0, 1.0, np.log(0.5), lg)]


def fitm(model, x, y, z, Dm, st):
    X = cm.design_matrix(x, y)
    bnds = BOUNDS[model] + [LG]

    def f(p):
        try:
            v = nll(model, p, z, X, Dm)[0]
            return v if np.isfinite(v) else 1e10
        except (np.linalg.LinAlgError, ValueError, FloatingPointError):
            return 1e10
    best = None
    for s in st:
        s = np.clip(np.array(s, float), [b[0] for b in bnds], [b[1] for b in bnds])
        r = minimize(f, s, method='L-BFGS-B', bounds=bnds, options={'ftol': 1e-12, 'gtol': 1e-7, 'maxiter': 400})
        if best is None or r.fun < best.fun:
            best = r
    p = best.x
    v, s2, _, _ = nll(model, p, z, X, Dm)
    logs, crps, mse = loo(model, p, s2, z, X, Dm)
    ls2 = float(np.log(s2))
    atb = [bool(min(pi - b[0], b[1] - pi) < 0.02) for pi, b in zip(p, bnds)]
    return dict(p=p.tolist(), nll=float(v), k=len(p) + 1, ls2=ls2, jet=float(jet(model, p, ls2)),
                rng=float(rng_km(model, p)), s2e=float(s2 * np.exp(p[-1])), logs=logs, crps=crps, mse=mse,
                atb=atb, nev=int(best.nfev))


def se_lphi(x, y, Dm, f):
    """SE of log phi (Matern nu=1) from the exact expected REML information at the estimate, range fixed (as in the paper)
    and range estimated."""
    la, s2 = f['p'][0], np.exp(f['ls2'])
    It = cm.info(x, y, la, 1.0, s2, f['s2e'], full=False, Dm=Dm)
    If = cm.info(x, y, la, 1.0, s2, f['s2e'], full=True, Dm=Dm)
    return float(np.sqrt(np.linalg.inv(It)[0, 0])), float(np.sqrt(np.linalg.inv(If)[0, 0]))


def run_day(dt):
    path = os.path.join(CK, f'{dt}.pkl')
    if os.path.exists(path):
        return path, 0.0
    t0 = time.time()
    x, y, z, _ = data.day(a, dt)
    Dm = cm.dist(x, y)
    idx = nested(len(x), dt)
    rec = dict(date=dt, n=len(x), A={}, B={})
    for s in (4, 2, 1):
        i = idx[s]
        xs, ys, zs, Ds = x[i], y[i], z[i], Dm[np.ix_(i, i)]
        out = {}
        out['mat'] = fitm('mat', xs, ys, zs, Ds, starts('mat', None))
        mf = dict(la=out['mat']['p'][0], lg=out['mat']['p'][-1])
        for m in ('mix11', 'mix12'):
            out[m] = fitm(m, xs, ys, zs, Ds, starts(m, mf))
        out['se'] = se_lphi(xs, ys, Ds, out['mat'])
        out['n'] = len(i)
        rec['A'][s] = out
    mf = dict(la=rec['A'][1]['mat']['p'][0], lg=rec['A'][1]['mat']['p'][-1])
    for m in ('matnu', 'gc'):
        rec['B'][m] = fitm(m, x, y, z, Dm, starts(m, mf))
    rec['sec'] = time.time() - t0
    tmp = path + '.tmp'
    with open(tmp, 'wb') as fh:
        pickle.dump(rec, fh)
    os.replace(tmp, path)
    return path, rec['sec']


def main(nproc):
    t = time.time()
    with ProcessPoolExecutor(nproc) as ex:
        done = 0
        for fut in as_completed([ex.submit(run_day, d) for d in ALL_DATES]):
            done += 1
            if done % 20 == 0:
                print(f'{done}/{len(ALL_DATES)} {time.time()-t:.0f} s', flush=True)
    print(f'all done {time.time()-t:.0f} s', flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'one':
        dt = ALL_DATES[0] if len(sys.argv) < 3 else type(ALL_DATES[0])(sys.argv[2])
        p, sec = run_day(dt)
        r = pickle.load(open(p, 'rb'))
        print(f'{dt}: {sec:.0f} s, n={r["n"]}')
        for s, o in r['A'].items():
            print(s, o['n'], 'se', np.round(o['se'], 3),
                  {m: (round(o[m]['jet'], 3), round(o[m]['nll'], 2), round(o[m]['rng']), round(o[m]['logs'], 3)) for m in ('mat', 'mix11', 'mix12')})
        print({m: (round(r['B'][m]['jet'], 3), round(r['B'][m]['nll'], 2), round(r['B'][m]['logs'], 3)) for m in ('matnu', 'gc')})
    elif sys.argv[1] == 'main':
        main(int(sys.argv[2]) if len(sys.argv) > 2 else 4)
