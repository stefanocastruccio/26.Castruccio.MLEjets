"""Pilot step 2 (nu fixed by pilot_nu.py's rule): nested fits on the 30 pilot days, information, diagnostics, quadrature (QV)
estimators, and the same code on Gaussian simulations at each day's fitted model (B0).
Usage: python3 pilot.py NU NSIM      -> out/pilot_real.pkl, out/pilot_sim.pkl
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np, pandas as pd, pickle, os, sys, time
from concurrent.futures import ProcessPoolExecutor
from scipy.stats import kurtosis
import data, common as cm
OUT = os.path.join(data.HERE, '..', 'out')
a = data.clean()
DATES = sorted(a.date.unique())[5::12][:30]
FRACS = (4, 2, 1)
NU = float(sys.argv[1]) if len(sys.argv) > 1 else 1.0
NSIM = int(sys.argv[2]) if len(sys.argv) > 2 else 5
x0, x1, y0, y1 = data.DOMAIN
AREA = (x1 - x0) * (y1 - y0)


def nested(n, dt):
    perm = np.random.default_rng(int(dt)).permutation(n)
    return {s: np.sort(perm[:int(round(n / s))]) for s in FRACS}


def fits_nested(x, y, z, Dm, idx, nu):
    out = {}
    f1 = cm.fit(x, y, z, nu, starts=((np.log(1 / 200), np.log(0.3)), (np.log(1 / 50), np.log(0.05)), (np.log(1 / 1000), np.log(0.01))), Dm=Dm)
    out[1] = f1
    for s in (2, 4):
        i = idx[s]
        out[s] = cm.fit(x[i], y[i], z[i], nu, starts=((f1['la'], f1['lg']), (np.log(1 / 200), np.log(0.3))), Dm=Dm[np.ix_(i, i)])
    return out


def infos(x, y, Dm, idx, f1, nu):
    """Theory and full information on each design, all at the full-density estimate."""
    s2 = np.exp(f1['ls2'])
    res = {}
    for s in FRACS:
        i = idx[s]
        D = Dm[np.ix_(i, i)]
        It = cm.info(x[i], y[i], f1['la'], nu, s2, f1['s2e'], Dm=D)
        If = cm.info(x[i], y[i], f1['la'], nu, s2, f1['s2e'], full=True, Dm=D)
        Vt, Vf = np.linalg.inv(It), np.linalg.inv(If)
        res[s] = dict(n=len(i), Vlphi=Vt[0, 0], Vs2e=Vt[1, 1], Vlphi_full=Vf[0, 0], Vla_full=Vf[1, 1], Vs2e_full=Vf[2, 2],
                      Itt=It[0, 0], Nn=cm.noise_crossover(len(i), AREA, np.exp(f1['lphi']), nu, f1['s2e']),
                      Nsamp=np.pi * np.sqrt(len(i) / AREA))
    return res


def run_day(args):
    dt, sim = args
    t0 = time.time()
    x, y, z, _ = data.day(a, dt)
    Dm = cm.dist(x, y)
    idx = nested(len(x), dt)
    rec = dict(date=dt, sim=sim)
    if sim >= 0:
        with open(os.path.join(OUT, f'_real_{NU}.pkl'), 'rb') as f:
            real = {r['date']: r for r in pickle.load(f)}
        truth = real[dt]['fit'][1]
        z = cm.simulate(x, y, truth, np.random.default_rng([int(dt), sim]), Dm)
        rec['truth'] = {k: truth[k] for k in ('la', 'lg', 'ls2', 'lphi', 's2e')}
    F = fits_nested(x, y, z, Dm, idx, NU)
    rec['fit'] = F
    rec['info'] = infos(x, y, Dm, idx, F[1], NU)
    e = cm.innovations(x, y, z, F[1], Dm)
    rec['kurt'] = kurtosis(e)
    if sim < 0:
        # halves test (west / east of x = 0)
        hv = {}
        for h, m in (('W', x < 0), ('E', x >= 0)):
            i = np.where(m)[0]
            D = Dm[np.ix_(i, i)]
            fh = cm.fit(x[i], y[i], z[i], NU, starts=((F[1]['la'], F[1]['lg']),), Dm=D)
            V = np.linalg.inv(cm.info(x[i], y[i], F[1]['la'], NU, np.exp(F[1]['ls2']), F[1]['s2e'], Dm=D))[0, 0]
            hv[h] = (fh['lphi'], V)
        rec['halves'] = hv
        # nu free at the two thinner designs (full density: pilot_nu.py)
        rec['nufree'] = {}
        for s in (4, 2):
            i = idx[s]
            rec['nufree'][s] = cm.fit(x[i], y[i], z[i], None, starts=((F[s]['la'], F[s]['lg'], NU), (np.log(1 / 200), np.log(0.3), 0.5)),
                                      Dm=Dm[np.ix_(i, i)])
    rec['sec'] = time.time() - t0
    return rec


def run_qv(args):
    rec, alpha_b, zsrc = args
    dt = rec['date']
    x, y, z, _ = data.day(a, dt)
    Dm = cm.dist(x, y)
    if rec['sim'] >= 0:
        with open(os.path.join(OUT, f'_real_{NU}.pkl'), 'rb') as f:
            real = {r['date']: r for r in pickle.load(f)}
        z = cm.simulate(x, y, real[dt]['fit'][1], np.random.default_rng([int(dt), rec['sim']]), Dm)
    idx = nested(len(x), dt)
    f1 = rec['fit'][1]
    Q = cm.Quad(data.DOMAIN, NU, alpha_b)
    out = {}
    for s in FRACS:
        i = idx[s]
        D = Dm[np.ix_(i, i)]
        S = np.exp(f1['ls2']) * cm.corr_matrix(D, f1['la'], f1['lg'], NU)
        out[s] = {k: Q.estimate(x[i], y[i], z[i], k, D, S) for k in ('a', 'f')}
    rec['qv'] = out
    return rec


if __name__ == '__main__':
    t = time.time()
    with ProcessPoolExecutor(4) as ex:
        real = list(ex.map(run_day, [(d, -1) for d in DATES]))
    with open(os.path.join(OUT, f'_real_{NU}.pkl'), 'wb') as f:
        pickle.dump(real, f)
    t_real = time.time() - t
    alpha_b = float(np.exp(np.median([r['fit'][1]['la'] for r in real])))
    t = time.time()
    with ProcessPoolExecutor(4) as ex:
        real = list(ex.map(run_qv, [(r, alpha_b, None) for r in real]))
        sims = list(ex.map(run_day, [(d, k) for d in DATES for k in range(NSIM)]))
        sims = list(ex.map(run_qv, [(r, alpha_b, None) for r in sims]))
    t_sim = time.time() - t
    with open(os.path.join(OUT, f'pilot_real_nu{NU}.pkl'), 'wb') as f:
        pickle.dump(dict(real=real, alpha_b=alpha_b, nu=NU), f)
    os.remove(os.path.join(OUT, f'_real_{NU}.pkl'))
    with open(os.path.join(OUT, f'pilot_sim_nu{NU}.pkl'), 'wb') as f:
        pickle.dump(dict(sim=sims, alpha_b=alpha_b, nu=NU), f)
    with open(os.path.join(OUT, f'runtime_nu{NU}.txt'), 'w') as f:
        f.write(f'real 30 days: {t_real:.0f} s wall (4 proc); QV real + {len(sims)} simulated days: {t_sim:.0f} s wall\n')
        f.write(f'per real day CPU (fits, info, halves, nu free at s=4,2): median {np.median([r["sec"] for r in real]):.1f} s; '
                f'per simulated day: median {np.median([r["sec"] for r in sims]):.1f} s\n')
    print(open(os.path.join(OUT, f'runtime_nu{NU}.txt')).read(), 'alpha_b', alpha_b)
