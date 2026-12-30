"""Pilot step 1: nu free, full density, 30 pilot days (determines the fixed nu by the rule of DESIGN.md A3)."""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np, pandas as pd, pickle, os, time, sys
from concurrent.futures import ProcessPoolExecutor
import data, common as cm
OUT = os.path.join(data.HERE, '..', 'out')
a = data.clean()
DATES = sorted(a.date.unique())[5::12][:30]


def run(dt):
    x, y, z, _ = data.day(a, dt)
    Dm = cm.dist(x, y)
    t = time.time()
    f = cm.fit(x, y, z, None, starts=((np.log(1 / 200), np.log(0.3), 0.5), (np.log(1 / 50), np.log(0.1), 1.0)), Dm=Dm)
    f.update(date=dt, n=len(x), sec=time.time() - t)
    return f


if __name__ == '__main__':
    with ProcessPoolExecutor(4) as ex:
        res = list(ex.map(run, DATES))
    df = pd.DataFrame([{k: v for k, v in r.items() if k != 'b'} for r in res])
    df.to_csv(os.path.join(OUT, 'pilot_nu.csv'), index=False)
    with open(os.path.join(OUT, 'pilot_nu.log'), 'w') as f:
        f.write(df[['date', 'n', 'nu', 'la', 'lg', 'lphi', 's2e', 'nubound', 'abound', 'gbound', 'sec']].round(3).to_string() + '\n')
        med = df.nu.median()
        nufix = min([0.5, 1.0, 1.5], key=lambda v: abs(v - med))
        f.write(f'median nu-hat {med:.3f} (IQR {df.nu.quantile(.25):.3f}-{df.nu.quantile(.75):.3f}); rule -> nu fixed = {nufix}\n')
        f.write(f'median range 1/alpha {np.exp(-df.la).median():.0f} km; median g {np.exp(df.lg).median():.3f}\n')
    print(open(os.path.join(OUT, 'pilot_nu.log')).read())
