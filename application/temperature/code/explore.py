"""Exploration before any likelihood fit: station map, per-day OLS-detrended residuals (kurtosis), pooled normalised
empirical semivariograms (isotropy, nugget), nearest-neighbour distances. Output: out/explore.log, out/explore.png."""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np, pandas as pd, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.stats import kurtosis, skew
from scipy.spatial import cKDTree
import data, os
OUT = os.path.join(data.HERE, '..', 'out')
a = data.clean()
dates = sorted(a.date.unique())
bins = np.array([0, 25, 50, 75, 100, 150, 200, 300, 400, 600])
dirs = 4
num = np.zeros((dirs, len(bins) - 1)); cnt = np.zeros_like(num)
rows = []
for dt in dates:
    x, y, z, _ = data.day(a, dt)
    X = np.column_stack([np.ones_like(x), x, y])
    b, *_ = np.linalg.lstsq(X, z, rcond=None)
    r = z - X @ b
    s2 = r.var()
    nn = cKDTree(np.column_stack([x, y])).query(np.column_stack([x, y]), 2)[0][:, 1]
    # adjacent-pair differences relative to residual variance
    i, j = np.triu_indices(len(x), 1)
    dx, dy = x[j] - x[i], y[j] - y[i]
    h = np.hypot(dx, dy)
    ang = np.mod(np.arctan2(dy, dx), np.pi)
    g = 0.5 * (r[j] - r[i]) ** 2 / s2
    bi = np.digitize(h, bins) - 1
    di = np.minimum((ang / (np.pi / dirs)).astype(int), dirs - 1)
    ok = (bi >= 0) & (bi < len(bins) - 1)
    np.add.at(num, (di[ok], bi[ok]), g[ok]); np.add.at(cnt, (di[ok], bi[ok]), 1)
    gl = 0.5 * np.mean(((r[j] - r[i]) ** 2)[h < 25])
    rows.append(dict(date=dt, n=len(x), sd_raw=z.std(), sd_res=np.sqrt(s2), r2=1 - s2 / z.var(), kurt=kurtosis(r), skew=skew(r),
                     nn_med=np.median(nn), g25=gl / s2))
df = pd.DataFrame(rows)
gam = num / cnt
with open(os.path.join(OUT, 'explore.log'), 'w') as f:
    f.write(f'days {len(df)}, stations/day median {df.n.median()} (min {df.n.min()}, max {df.n.max()}), domain {data.DOMAIN} km\n')
    f.write(f'nearest-neighbour distance (km), median over days of the median: {df.nn_med.median():.1f}\n')
    f.write(df[['sd_raw', 'sd_res', 'r2', 'kurt', 'skew', 'g25']].describe(percentiles=[.1, .5, .9]).round(3).to_string() + '\n')
    f.write('excess kurtosis of OLS residuals: fraction of days with |kurt| > 1: %.2f; > 2: %.2f\n' % (np.mean(np.abs(df['kurt']) > 1), np.mean(np.abs(df['kurt']) > 2)))
    f.write('pooled normalised semivariogram gamma(h)/var(resid) by direction (0=E-W, 45, 90=N-S, 135 deg) and distance bin\n')
    f.write('bins ' + str(list(zip(bins[:-1], bins[1:]))) + '\n')
    for k in range(dirs):
        f.write(f'dir {k*180//dirs:3d}: ' + ' '.join(f'{v:.3f}' for v in gam[k]) + '\n')
    f.write('pairs per bin (dir 0): ' + ' '.join(str(int(v)) for v in cnt[0]) + '\n')
    # small-lag log-log slopes (all directions pooled)
    gp = num.sum(0) / cnt.sum(0)
    mids = 0.5 * (bins[1:] + bins[:-1])
    f.write('pooled gamma: ' + ' '.join(f'{v:.3f}' for v in gp) + '\n')
    f.write('local log-log slopes: ' + ' '.join(f'{np.log(gp[i+1]/gp[i])/np.log(mids[i+1]/mids[i]):.2f}' for i in range(len(gp) - 1)) + '\n')
    for m in [1, 4, 7, 10]:
        s = df[pd.to_datetime(df.date.astype(str)).dt.month == m]
        f.write(f'month {m}: sd_res {s.sd_res.median():.2f}, kurt {s['kurt'].median():.2f}, g25 {s.g25.median():.3f}\n')
fig, ax = plt.subplots(1, 3, figsize=(15, 4.5))
x, y, z, _ = data.day(a, dates[0])
s = ax[0].scatter(x, y, c=z, s=12, cmap='RdBu_r'); plt.colorbar(s, ax=ax[0]); ax[0].set_title(f'anomaly {dates[0]} (n={len(x)})'); ax[0].set_aspect('equal')
mids = 0.5 * (bins[1:] + bins[:-1])
for k in range(dirs):
    ax[1].plot(mids, gam[k], 'o-', label=f'{k*180//dirs} deg')
ax[1].set_xscale('log'); ax[1].set_yscale('log'); ax[1].legend(); ax[1].set_xlabel('km'); ax[1].set_title('normalised semivariogram, pooled days')
ax[2].hist(df['kurt'], 40); ax[2].set_title('excess kurtosis of OLS residuals (per day)')
plt.tight_layout(); plt.savefig(os.path.join(OUT, 'explore.png'), dpi=90)
df.to_csv(os.path.join(OUT, 'explore_days.csv'), index=False)
