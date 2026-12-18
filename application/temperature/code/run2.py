"""Stage 2 (plains domain, DESIGN.md Part D): full year 2024, nested random thinning 1/16..1, real days and Gaussian simulations
on the same station layouts. Checkpoint per task in data/raw/run_plains/ (not committed); rerunning resumes.

Usage (TEMP_REGION=plains is set below):
  python3 run2.py pilot              -> nu rule on the 30 pilot days (nu free, full density) and alpha_b (median full-density
                                        alpha-hat at the fixed nu): out/plains_pilot.log, out/plains_fixed.json
  python3 run2.py main [NPROC]       -> all real days, then NSIM simulations per day (resumable)
  python3 run2.py bench              -> timing on simulated fields at stage-1 parameters (no fit to the real data)
"""
import os, sys
os.environ['TEMP_REGION'] = 'plains'
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np, pandas as pd, pickle, json, time
from concurrent.futures import ProcessPoolExecutor, as_completed
from scipy.stats import kurtosis
import data, common as cm

OUT = os.path.join(data.HERE, '..', 'out')
CK = os.path.join(data.RAW, 'run_plains')
os.makedirs(CK, exist_ok=True)
a = data.clean()
ALL_DATES = sorted(a.date.unique())
PILOT = ALL_DATES[5::12][:30]                   # the stage-1 pilot dates
FRACS = (16, 8, 4, 2, 1)
NSIM = 4                                        # simulations per day (DESIGN.md D3)
NUFREE_SIM = (0,)                               # simulation indices that also get the nu-free fits at every density
x0, x1, y0, y1 = data.DOMAIN
AREA = (x1 - x0) * (y1 - y0)
STARTS = ((np.log(1 / 200), np.log(0.3)), (np.log(1 / 50), np.log(0.05)), (np.log(1 / 1000), np.log(0.01)))


def fixed():
    return json.load(open(os.path.join(OUT, 'plains_fixed.json')))


def nested(n, dt):
    perm = np.random.default_rng(int(dt)).permutation(n)
    return {s: np.sort(perm[:int(round(n / s))]) for s in FRACS}


def fits_nested(x, y, z, Dm, idx, nu):
    out = {1: cm.fit(x, y, z, nu, starts=STARTS, Dm=Dm)}
    prev = out[1]
    for s in (2, 4, 8, 16):
        i = idx[s]
        st = ((out[1]['la'], out[1]['lg']), (prev['la'], prev['lg']), STARTS[0])
        out[s] = prev = cm.fit(x[i], y[i], z[i], nu, starts=st, Dm=Dm[np.ix_(i, i)])
    return out


def moments(x, y, Dm, idx, f1, nu):
    """Exact expected informations (3x3: log phi, log alpha, s2e) on every design, the joint Gaussian and kurtosis blocks of the
    scores (parametric sandwich), and the leading-order asymptotic information of Theorem 4(a), all at the full-density fit."""
    s2 = np.exp(f1['ls2'])
    des = [idx[s] for s in FRACS]
    I, G, H = cm.score_blocks(x, y, Dm, f1['la'], nu, s2, f1['s2e'], des)
    phi = np.exp(f1['lphi'])
    res = dict(I=I, G=G, H=H, n=[len(i) for i in des],
               Iasym=[cm.asym_info_lphi(len(i), AREA, f1['la'], nu, phi, f1['s2e']) for i in des],
               Nn=[cm.noise_crossover(len(i), AREA, phi, nu, f1['s2e']) for i in des],
               Nsamp=[np.pi * np.sqrt(len(i) / AREA) for i in des])
    return res


def halves(x, y, z, Dm, f1, nu):
    """log phi-hat on the W/E and S/N halves of D (fixed nu), each with its finite-sample variance at the full-density fit."""
    hv = {}
    for h, m in (('W', x < 0), ('E', x >= 0), ('S', y < 0), ('N', y >= 0)):
        i = np.where(m)[0]
        D = Dm[np.ix_(i, i)]
        fh = cm.fit(x[i], y[i], z[i], nu, starts=((f1['la'], f1['lg']), STARTS[0]), Dm=D)
        If = cm.info(x[i], y[i], f1['la'], nu, np.exp(f1['ls2']), f1['s2e'], full=True, Dm=D)
        hv[h] = (fh['lphi'], np.linalg.inv(If)[0, 0], np.linalg.inv(If[np.ix_([0, 2], [0, 2])])[0, 0])
    return hv


def qv(x, y, z, Dm, idx, f1, nu, alpha_b):
    Q = cm.Quad(data.DOMAIN, nu, alpha_b, lattice='iso')
    out = {}
    for s in FRACS:
        i = idx[s]
        D = Dm[np.ix_(i, i)]
        S = np.exp(f1['ls2']) * cm.corr_matrix(D, f1['la'], f1['lg'], nu)
        out[s] = {k: Q.estimate(x[i], y[i], z[i], k, D, S) for k in ('a', 'f')}
    return out


def nufree(x, y, z, Dm, idx, F, nu):
    out = {}
    for s in FRACS:
        i = idx[s]
        out[s] = cm.fit(x[i], y[i], z[i], None, starts=((F[s]['la'], F[s]['lg'], nu), (np.log(1 / 200), np.log(0.3), 0.5)),
                        Dm=Dm[np.ix_(i, i)])
    return out


def strip(f):
    return {k: (float(v) if np.ndim(v) == 0 else v) for k, v in f.items()}


def ck_path(dt, sim):
    return os.path.join(CK, f'{dt}_{"real" if sim < 0 else "sim%d" % sim}.pkl')


def run_task(args):
    dt, sim = args
    path = ck_path(dt, sim)
    if os.path.exists(path):
        return path, 0.0
    t0 = time.time()
    fx = fixed()
    nu, alpha_b = fx['nu'], fx['alpha_b']
    x, y, z, _ = data.day(a, dt)
    Dm = cm.dist(x, y)
    idx = nested(len(x), dt)
    rec = dict(date=dt, sim=sim, nu=nu)
    if sim >= 0:
        truth = pickle.load(open(ck_path(dt, -1), 'rb'))['fit'][1]
        z = cm.simulate(x, y, truth, np.random.default_rng([int(dt), sim]), Dm)
        rec['truth'] = {k: truth[k] for k in ('la', 'lg', 'ls2', 'lphi', 's2e')}
    F = fits_nested(x, y, z, Dm, idx, nu)
    rec['fit'] = {s: strip(f) for s, f in F.items()}
    rec['mom'] = moments(x, y, Dm, idx, F[1], nu)
    e = cm.innovations(x, y, z, F[1], Dm)
    rec['kurt'] = float(kurtosis(e))
    rec['halves'] = halves(x, y, z, Dm, F[1], nu)
    rec['qv'] = qv(x, y, z, Dm, idx, F[1], nu, alpha_b)
    if sim < 0 or sim in NUFREE_SIM:
        rec['nufree'] = {s: strip(f) for s, f in nufree(x, y, z, Dm, idx, F, nu).items()}
    rec['sec'] = time.time() - t0
    tmp = path + '.tmp'
    with open(tmp, 'wb') as f:
        pickle.dump(rec, f)
    os.replace(tmp, path)                       # atomic: a killed task leaves no partial checkpoint
    return path, rec['sec']


def pilot():
    with ProcessPoolExecutor(4) as ex:
        res = list(ex.map(_pilot_one, PILOT))
    df = pd.DataFrame(res)
    med = df.nu.median()
    nufix = min([0.5, 1.0, 1.5], key=lambda v: abs(v - med))
    with ProcessPoolExecutor(4) as ex:
        las = list(ex.map(_pilot_fixed, [(dt, nufix) for dt in PILOT]))
    df['la_fixed'] = [r[0] for r in las]
    df['abound_fixed'] = [r[1] for r in las]
    alpha_b = float(np.exp(np.median(df.la_fixed)))
    L = [df.round(3).to_string(),
         f'median nu-hat {med:.3f} (IQR {df.nu.quantile(.25):.3f}-{df.nu.quantile(.75):.3f}); at bound {df.nubound.mean():.2f}; '
         f'rule -> nu fixed = {nufix}',
         f'alpha_b = median full-density alpha-hat at nu = {nufix}: {alpha_b:.6f} /km (range {1/alpha_b:.0f} km); '
         f'alpha at bound {df.abound_fixed.mean():.2f}',
         f'|D| alpha_b^2 = {AREA * alpha_b**2:.2f} (stage 1: 1.78)']
    open(os.path.join(OUT, 'plains_pilot.log'), 'w').write('\n'.join(L) + '\n')
    json.dump(dict(nu=nufix, alpha_b=alpha_b, nu_median=med), open(os.path.join(OUT, 'plains_fixed.json'), 'w'))
    print('\n'.join(L))


def _pilot_one(dt):
    x, y, z, _ = data.day(a, dt)
    Dm = cm.dist(x, y)
    t = time.time()
    f = cm.fit(x, y, z, None, starts=((np.log(1 / 200), np.log(0.3), 0.5), (np.log(1 / 50), np.log(0.1), 1.0),
                                      (np.log(1 / 1000), np.log(0.01), 1.5)), Dm=Dm)
    return dict(date=dt, n=len(x), sec=time.time() - t, **{k: f[k] for k in ('nu', 'la', 'lg', 'lphi', 's2e', 'nubound', 'abound', 'gbound')})


def _pilot_fixed(args):
    dt, nu = args
    x, y, z, _ = data.day(a, dt)
    f = cm.fit(x, y, z, nu, starts=STARTS)
    return f['la'], f['abound']


def bench():
    """Timing on simulated fields at stage-1 parameters (no fit to the real plains data)."""
    dt = PILOT[0]
    x, y, _, _ = data.day(a, dt)
    Dm = cm.dist(x, y)
    idx = nested(len(x), dt)
    tr = dict(la=np.log(1 / 584), lg=np.log(0.1), ls2=np.log(5.0), nu=1.0, b=np.zeros(3))
    z = cm.simulate(x, y, tr, np.random.default_rng(0), Dm)
    t = time.time(); F = fits_nested(x, y, z, Dm, idx, 1.0); t1 = time.time() - t
    t = time.time(); moments(x, y, Dm, idx, F[1], 1.0); t2 = time.time() - t
    t = time.time(); halves(x, y, z, Dm, F[1], 1.0); t3 = time.time() - t
    t = time.time(); qv(x, y, z, Dm, idx, F[1], 1.0, 1 / 584); t4 = time.time() - t
    t = time.time(); nufree(x, y, z, Dm, idx, F, 1.0); t5 = time.time() - t
    print(f'n={len(x)}: nested fits {t1:.1f} s, moments {t2:.1f} s, halves {t3:.1f} s, QV {t4:.1f} s, nu free (5 designs) {t5:.1f} s')


def main(nproc):
    t = time.time()
    tasks = [(d, -1) for d in ALL_DATES]
    with ProcessPoolExecutor(nproc) as ex:
        done = 0
        for fut in as_completed([ex.submit(run_task, tk) for tk in tasks]):
            done += 1
            if done % 20 == 0:
                print(f'real {done}/{len(tasks)} {time.time()-t:.0f} s', flush=True)
    tasks = [(d, k) for k in range(NSIM) for d in ALL_DATES]
    with ProcessPoolExecutor(nproc) as ex:
        done = 0
        for fut in as_completed([ex.submit(run_task, tk) for tk in tasks]):
            done += 1
            if done % 50 == 0:
                print(f'sim {done}/{len(tasks)} {time.time()-t:.0f} s', flush=True)
    print(f'all done {time.time()-t:.0f} s', flush=True)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'pilot':
        pilot()
    elif cmd == 'bench':
        bench()
    elif cmd == 'main':
        main(int(sys.argv[2]) if len(sys.argv) > 2 else 4)
