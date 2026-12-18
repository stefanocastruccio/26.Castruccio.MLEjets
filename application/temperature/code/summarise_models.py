"""Summary of the model check (models.py): LaTeX rows for the supplement table and the numbers quoted in Section 6.
Reads out/run_models.tgz (one pickle per day). Usage: python3 summarise_models.py"""
import os, io, tarfile, pickle
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
TGZ = os.path.join(HERE, '..', 'out', 'run_models.tgz')


def load():
    with tarfile.open(TGZ) as t:
        return [pickle.load(io.BytesIO(t.extractfile(m).read())) for m in t.getmembers() if m.name.endswith('.pkl')]


def main():
    R = load()
    print(f'{len(R)} days, median n {np.median([r["n"] for r in R]):.0f}')
    for s in (4, 2, 1):
        A = [r['A'][s] for r in R]
        jm = np.array([a['mat']['jet'] for a in A]); se = np.array([a['se'][1] for a in A])
        n = np.median([a['n'] for a in A])
        for m, lab in (('mix11', 'two ranges'), ('mix12', r'$\nu=1$ and $\nu=2$')):
            d = np.array([a[m]['jet'] for a in A]) - jm
            dl = np.array([a['mat']['nll'] - a[m]['nll'] for a in A])
            aic = np.mean(dl > (A[0][m]['k'] - A[0]['mat']['k']))
            rr = np.array([a[m]['rng'] for a in A]) / np.array([a['mat']['rng'] for a in A])
            q1, q3 = np.percentile(d, [25, 75])
            r1, r3 = np.percentile(rr, [25, 75])
            print(f'{n:.0f} & {lab} & {np.median(se):.2f} & ${np.median(d):+.2f}$ & $[{q1:+.2f},{q3:+.2f}]$ & {np.mean(abs(d / se) > 2):.2f}'
                  f' & {np.median(dl):.2f} & {aic:.2f} & {r1:.2f}--{r3:.2f}\\\\')
    B = [r['B'] for r in R]
    nm = np.array([b['matnu']['jet'] for b in B]); ng = np.array([b['gc']['jet'] for b in B])
    k = nm < 0.95
    dl = np.array([b['matnu']['nll'] - b['gc']['nll'] for b in B])
    q1, q3 = np.percentile(ng[k] - nm[k], [25, 75])
    print(f'smoothness: Matern nu median {np.median(nm):.2f}, GC {np.median(ng):.2f}; days nu_M<0.95 {k.mean():.2f}: '
          f'median diff {np.median(ng[k] - nm[k]):+.2f} [{q1:+.2f},{q3:+.2f}], corr {np.corrcoef(nm[k], ng[k])[0, 1]:.2f}; '
          f'GC loglik gain median {np.median(dl):.2f}, AIC prefers GC {np.mean(dl > 1):.2f}')
    for m in ('mix11', 'mix12'):
        g = [r['A'][1][m]['logs'] - r['A'][1]['mat']['logs'] for r in R]
        print(f'LOO log score gain {m}: median {np.median(g):+.5f}')
    print(f'LOO log score gain gc vs matnu: median {np.median([b["gc"]["logs"] - b["matnu"]["logs"] for b in B]):+.5f}')


if __name__ == '__main__':
    main()
