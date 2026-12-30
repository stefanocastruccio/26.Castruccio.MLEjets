"""Closed-form estimator against maximum likelihood WITHOUT measurement error, the setting of the quadrature corollary
(supplement, cor:quad). For each day of 2024 and at that day's stations, simulate NSIM fields from the Matern model (nu = 1)
estimated from all of that day's data (stage-2 run, data/raw/run_plains/<date>_real.pkl), with the nugget set to zero, and on
the nested designs 1/16..1 compare:
  ML   REML for (log alpha, log sigma^2) with no nugget (a jitter of 1e-8 sigma^2 on the diagonal, also in the simulation);
  QV   the quadrature estimator on the narrow ('a') and wide ('f') bands, exactly as in run2.qv.
Also the exact standard error of log phi-hat (range estimated) at the truth.
Output: one pickle per day in data/raw/run_nonugget/, then summary with `python3 nonugget.py summary`.
Usage (from code/):  python3 nonugget.py one 20240101 | main 24 | summary
"""
import os, sys, time, pickle
os.environ['TEMP_REGION'] = 'plains'          # must be set before data is imported
import numpy as np
from concurrent.futures import ProcessPoolExecutor, as_completed
from scipy.optimize import minimize
import data, common as cm
from run2 import ALL_DATES, nested, a, FRACS, ck_path, fixed

CK = os.path.join(data.RAW, 'run_nonugget')
os.makedirs(CK, exist_ok=True)
NSIM = 4
LG0 = np.log(1e-8)            # jitter (relative to sigma^2), fixed


def fit0(x, y, z, Dm, starts):
    X = cm.design_matrix(x, y)

    def f(p):
        try:
            return cm._reml(z, X, cm.corr_matrix(Dm, p[0], LG0, 1.0))[0]
        except (np.linalg.LinAlgError, ValueError):
            return 1e10
    best = None
    for s in starts:
        r = minimize(f, [s], method='L-BFGS-B', bounds=[cm.LA_B], options={'ftol': 1e-12, 'gtol': 1e-7, 'maxiter': 300})
        if best is None or r.fun < best.fun:
            best = r
    la = float(best.x[0])
    _, s2, _, _ = cm._reml(z, X, cm.corr_matrix(Dm, la, LG0, 1.0))
    return dict(la=la, ls2=float(np.log(s2)), lphi=float(np.log(s2) + 2 * la),
                abound=bool(min(la - cm.LA_B[0], cm.LA_B[1] - la) < 0.02))


def se_lphi(x, y, Dm, la, s2):
    """Exact expected REML information for (log phi, log alpha) at the truth (noise variance known, = jitter)."""
    I = cm.info(x, y, la, 1.0, s2, s2 * np.exp(LG0), full=True, Dm=Dm)
    return float(np.sqrt(np.linalg.inv(I[:2, :2])[0, 0]))


def run_day(dt):
    path = os.path.join(CK, f'{dt}.pkl')
    if os.path.exists(path):
        return path, 0.0
    t0 = time.time()
    fx = fixed()
    alpha_b = fx['alpha_b']
    x, y, _, _ = data.day(a, dt)
    Dm = cm.dist(x, y)
    idx = nested(len(x), dt)
    tr = pickle.load(open(ck_path(dt, -1), 'rb'))['fit'][1]
    truth = dict(la=tr['la'], lg=LG0, ls2=tr['ls2'], nu=1.0, b=tr['b'])
    s2 = np.exp(tr['ls2'])
    Q = cm.Quad(data.DOMAIN, 1.0, alpha_b, lattice='iso')
    rec = dict(date=dt, truth=dict(la=tr['la'], ls2=tr['ls2'], lphi=tr['ls2'] + 2 * tr['la']), sims=[],
               se={s: se_lphi(x[idx[s]], y[idx[s]], Dm[np.ix_(idx[s], idx[s])], tr['la'], s2) for s in FRACS},
               n={s: len(idx[s]) for s in FRACS})
    for k in range(NSIM):
        z = cm.simulate(x, y, truth, np.random.default_rng([int(dt), 100 + k]), Dm)
        out = {}
        for s in FRACS:
            i = idx[s]
            D = Dm[np.ix_(i, i)]
            ml = fit0(x[i], y[i], z[i], D, (tr['la'], np.log(1 / 200), np.log(1 / 1000)))
            S = s2 * cm.corr_matrix(D, tr['la'], LG0, 1.0)
            qa = Q.estimate(x[i], y[i], z[i], 'a', D, S)
            qf = Q.estimate(x[i], y[i], z[i], 'f', D, S)
            out[s] = dict(ml=ml, qa=qa['lq'], qf=qf['lq'], qaE=float(np.log(qa['Eq'])), qfE=float(np.log(qf['Eq'])),
                          nka=qa['nk'], nkf=qf['nk'])
        rec['sims'].append(out)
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


def summary(src=CK):
    import glob
    R = [pickle.load(open(f, 'rb')) for f in sorted(glob.glob(os.path.join(src, '*.pkl')))]
    print(f'{len(R)} days')
    print(' n    SD(ML)  SD(QVa) SD(QVf)  ratio_a ratio_f  bias_a  bias_f  SE(exact)  ML at bound')
    for s in FRACS:
        e = {c: [] for c in ('ml', 'qa', 'qf')}
        bnd = []
        for r in R:
            t = r['truth']['lphi']
            for o in r['sims']:
                e['ml'].append(o[s]['ml']['lphi'] - t); e['qa'].append(o[s]['qa'] - t); e['qf'].append(o[s]['qf'] - t)
                bnd.append(o[s]['ml']['abound'])
        sd = {c: np.std(v, ddof=1) for c, v in e.items()}
        n = np.mean([r['n'][s] for r in R]); se = np.median([r['se'][s] for r in R])
        print(f'{n:4.0f}  {sd["ml"]:.3f}   {sd["qa"]:.3f}   {sd["qf"]:.3f}   {sd["qa"]/sd["ml"]:.2f}    {sd["qf"]/sd["ml"]:.2f}'
              f'   {np.mean(e["qa"]):+.2f}   {np.mean(e["qf"]):+.2f}   {se:.3f}     {np.mean(bnd):.2f}')


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'one':
        dt = ALL_DATES[0] if len(sys.argv) < 3 else type(ALL_DATES[0])(sys.argv[2])
        p, sec = run_day(dt)
        print(f'{dt}: {sec:.0f} s'); summary()
    elif cmd == 'main':
        main(int(sys.argv[2]) if len(sys.argv) > 2 else 4)
    elif cmd == 'summary':
        summary(sys.argv[2] if len(sys.argv) > 2 else CK)
