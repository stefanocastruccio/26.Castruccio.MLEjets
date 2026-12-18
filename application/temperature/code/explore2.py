"""Stage 2, likelihood-free exploration of the plains domain (DESIGN.md D1), before any likelihood fit on it.
Station counts, terrain, anomaly Gaussianity, empirical semivariograms (pooled, directional, N/S halves, by season), stationarity
of the variance (N vs S, by month), and a weighted-least-squares Matern(nu = 1) + nugget fit to the pooled normalised
semivariogram (likelihood-free) to gauge |D| alpha^2. Usage: TEMP_REGION=plains python3 explore2.py -> out/explore_plains.{log,png}
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import numpy as np, pandas as pd, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.stats import kurtosis, skew
from scipy.spatial import cKDTree
from scipy.optimize import least_squares
import data, common as cm
assert data.REGION == 'plains'
OUT = os.path.join(data.HERE, '..', 'out')
a = data.clean()
raw = data.anomalies()
al = pd.read_csv(os.path.join(data.CACHE, 'alignment_TMAX_2024.csv'))
dates = sorted(a.date.unique())
x0, x1, y0, y1 = data.DOMAIN
AREA = (x1 - x0) * (y1 - y0)
bins = np.array([0, 25, 50, 75, 100, 150, 200, 300, 400, 600, 800, 1000, 1300])
mids = 0.5 * (bins[1:] + bins[:-1])
dirs = 4
num = np.zeros((dirs, len(bins) - 1)); cnt = np.zeros_like(num)
numh = np.zeros((2, len(bins) - 1)); cnth = np.zeros_like(numh)        # S / N halves (y < 0, y >= 0), pairs within a half
nums = np.zeros((4, len(bins) - 1)); cnts = np.zeros_like(nums)        # seasons DJF, MAM, JJA, SON
rows = []
for dt in dates:
    x, y, z, _ = data.day(a, dt)
    X = np.column_stack([np.ones_like(x), x, y])
    b, *_ = np.linalg.lstsq(X, z, rcond=None)
    r = z - X @ b
    s2 = r.var()
    nn = cKDTree(np.column_stack([x, y])).query(np.column_stack([x, y]), 2)[0][:, 1]
    i, j = np.triu_indices(len(x), 1)
    dx, dy = x[j] - x[i], y[j] - y[i]
    h = np.hypot(dx, dy)
    ang = np.mod(np.arctan2(dy, dx), np.pi)
    g = 0.5 * (r[j] - r[i]) ** 2 / s2
    bi = np.digitize(h, bins) - 1
    di = np.minimum((ang / (np.pi / dirs)).astype(int), dirs - 1)
    ok = (bi >= 0) & (bi < len(bins) - 1)
    np.add.at(num, (di[ok], bi[ok]), g[ok]); np.add.at(cnt, (di[ok], bi[ok]), 1)
    hs = ((y[i] >= 0) & (y[j] >= 0)).astype(int)
    same = ((y[i] >= 0) == (y[j] >= 0)) & ok
    np.add.at(numh, (hs[same], bi[same]), g[same]); np.add.at(cnth, (hs[same], bi[same]), 1)
    mo = int(str(dt)[4:6]); se = {12: 0, 1: 0, 2: 0, 3: 1, 4: 1, 5: 1, 6: 2, 7: 2, 8: 2}.get(mo, 3)
    np.add.at(nums, (np.full(ok.sum(), se), bi[ok]), g[ok]); np.add.at(cnts, (np.full(ok.sum(), se), bi[ok]), 1)
    rows.append(dict(date=dt, month=mo, n=len(x), sd_raw=z.std(), sd_res=np.sqrt(s2), r2=1 - s2 / z.var(), kurt=kurtosis(r),
                     skew=skew(r), nn_med=np.median(nn), g25=0.5 * np.mean(((r[j] - r[i]) ** 2)[h < 25]) / s2,
                     sdS=r[y < 0].std(), sdN=r[y >= 0].std(), kS=kurtosis(r[y < 0]), kN=kurtosis(r[y >= 0])))
df = pd.DataFrame(rows)
gam, gamh, gams = num / cnt, numh / cnth, nums / cnts
gp = num.sum(0) / cnt.sum(0)


def matern_vg(p, h):
    """normalised semivariogram: nugget c0 + c1 (1 - M_1(h / rho)), parameters log(c0), log(c1), log(rho)"""
    c0, c1, rho = np.exp(p)
    return c0 + c1 * (1 - cm.matern_corr(h / rho, 1.0))


w = np.sqrt(cnt.sum(0)) / np.maximum(gp, 1e-3)          # Cressie-type weights
fitv = least_squares(lambda p: w * (matern_vg(p, mids) - gp), np.log([0.2, 1.0, 300.0]))
c0, c1, rho = np.exp(fitv.x)
fit_half = [np.exp(least_squares(lambda p: np.sqrt(cnth[k]) / np.maximum(gamh[k], 1e-3) * (matern_vg(p, mids) - gamh[k]),
                                 np.log([0.2, 1.0, 300.0])).x) for k in range(2)]
st = a.drop_duplicates('id')
L = []
P = L.append
P(f'domain {data.DOMAIN} km (LAEA centre {data.LON0}, {data.LAT0}); |D| = {AREA/1e6:.3f} Mkm^2 (stage 1: 0.608)')
P(f'stations: raw anomalies {raw.id.nunique()} ids; alignment QC dropped {int((~al.keep).sum())} of {len(al)} '
  f'({int(((al.cm1 > al.c0) | (al.cp1 > al.c0)).sum())} out of phase); kept {st.id.nunique()}')
P(f'after QC: stations/day median {df.n.median():.0f} (min {df.n.min()}, max {df.n.max()}); '
  f'day-level QC removed {1 - len(a) / len(raw[raw.id.isin(al.id[al.keep])].drop_duplicates(["id", "date"])):.3f} of observations')
P(f'nearest-neighbour distance (km), median over days of the median: {df.nn_med.median():.1f}; mean spacing (|D|/n)^1/2 '
  f'{np.sqrt(AREA / df.n.median()):.1f}')
P(f'longitude {st.lon.min():.2f}..{st.lon.max():.2f}, latitude {st.lat.min():.2f}..{st.lat.max():.2f}')
P('station elevation (m): ' + ' '.join(f'q{int(q*100)} {st.elev.quantile(q):.0f}' for q in (0, .05, .25, .5, .75, .95, 1)))
for lo, hi in ((-101, -98), (-98, -95), (-95, -92), (-92, -88)):
    s = st[(st.lon >= lo) & (st.lon < hi)]
    P(f'  lon [{lo},{hi}): {len(s)} stations, elevation median {s.elev.median():.0f} m, 5-95% {s.elev.quantile(.05):.0f}-{s.elev.quantile(.95):.0f}')
P(df[['sd_raw', 'sd_res', 'r2', 'kurt', 'skew', 'g25']].describe(percentiles=[.1, .5, .9]).round(3).to_string())
P('excess kurtosis of OLS residuals: fraction of days > 1: %.2f; > 2: %.2f' % (np.mean(df['kurt'] > 1), np.mean(df['kurt'] > 2)))
P('bins ' + str(list(zip(bins[:-1].tolist(), bins[1:].tolist()))))
P('pooled normalised semivariogram by direction (0=E-W, 45, 90=N-S, 135 deg):')
for k in range(dirs):
    P(f'  dir {k*180//dirs:3d}: ' + ' '.join(f'{v:.3f}' for v in gam[k]))
P('  pooled : ' + ' '.join(f'{v:.3f}' for v in gp))
P('  S half : ' + ' '.join(f'{v:.3f}' for v in gamh[0]))
P('  N half : ' + ' '.join(f'{v:.3f}' for v in gamh[1]))
for k, sname in enumerate(('DJF', 'MAM', 'JJA', 'SON')):
    P(f'  {sname}    : ' + ' '.join(f'{v:.3f}' for v in gams[k]))
P('  pairs per bin (all dirs): ' + ' '.join(str(int(v)) for v in cnt.sum(0)))
P('local log-log slopes (pooled): ' + ' '.join(f'{np.log(gp[i+1]/gp[i])/np.log(mids[i+1]/mids[i]):.2f}' for i in range(len(gp) - 1)))
P(f'WLS Matern(nu=1)+nugget fit to the pooled normalised semivariogram (likelihood-free): nugget {c0:.3f}, partial sill {c1:.3f}, '
  f'range 1/alpha {rho:.0f} km -> |D| alpha^2 = {AREA / rho**2:.1f} (stage 1 at its WLS-free REML median range 584 km: 1.8; '
  f'this domain at 584 km: {AREA / 584**2:.1f})')
P(f'  same fit, S half: range {fit_half[0][2]:.0f} km, nugget {fit_half[0][0]:.3f}; N half: range {fit_half[1][2]:.0f} km, nugget {fit_half[1][0]:.3f}')
P('variance stationarity: median over days of SD(resid) S half / N half: %.2f (IQR %.2f-%.2f)' % (
    np.median(df.sdS / df.sdN), np.quantile(df.sdS / df.sdN, .25), np.quantile(df.sdS / df.sdN, .75)))
P('kurtosis S half median %.2f, N half %.2f' % (df.kS.median(), df.kN.median()))
for m in range(1, 13):
    s = df[df.month == m]
    P(f'month {m:2d}: n {s.n.median():.0f}, sd_res {s.sd_res.median():.2f}, SD ratio S/N {np.median(s.sdS / s.sdN):.2f}, '
      f'kurt {s["kurt"].median():.2f}, g25 {s.g25.median():.3f}')
open(os.path.join(OUT, 'explore_plains.log'), 'w').write('\n'.join(L) + '\n')
print('\n'.join(L))
fig, ax = plt.subplots(1, 4, figsize=(19, 5))
x, y, z, _ = data.day(a, dates[0])
s = ax[0].scatter(x, y, c=z, s=8, cmap='RdBu_r'); plt.colorbar(s, ax=ax[0]); ax[0].set_aspect('equal')
ax[0].set_title(f'anomaly {dates[0]} (n={len(x)})')
for k in range(dirs):
    ax[1].plot(mids, gam[k], 'o-', ms=3, label=f'{k*180//dirs} deg')
hh = np.geomspace(5, 1300, 100)
ax[1].plot(hh, matern_vg(fitv.x, hh), 'k--', label='WLS Matern(1)+nugget')
ax[1].set_xscale('log'); ax[1].set_yscale('log'); ax[1].legend(fontsize=7); ax[1].set_xlabel('km')
ax[1].set_title('normalised semivariogram, pooled days')
ax[2].plot(mids, gamh[0], 'o-', label='S half'); ax[2].plot(mids, gamh[1], 's-', label='N half')
for k, sname in enumerate(('DJF', 'MAM', 'JJA', 'SON')):
    ax[2].plot(mids, gams[k], ':', label=sname)
ax[2].set_xscale('log'); ax[2].set_yscale('log'); ax[2].legend(fontsize=7); ax[2].set_title('halves and seasons')
ax[3].hist(df['kurt'], 40); ax[3].set_title('excess kurtosis of OLS residuals (per day)')
plt.tight_layout(); plt.savefig(os.path.join(OUT, 'explore_plains.png'), dpi=80)
df.to_csv(os.path.join(OUT, 'explore_plains_days.csv'), index=False, float_format='%.4g')
