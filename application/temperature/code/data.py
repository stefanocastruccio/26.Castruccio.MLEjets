"""GHCN-Daily extraction, projection, station climatology and daily anomalies (temperature application).

Field: TMAX reported by morning observers (observation hour 06-08 local time), i.e. the maximum temperature over the 24 h ending at
about 07 LT. Every station in the analysis measures the same 24-h window, so no time-of-observation mixing. Units: km, deg C.
Climatology: per station, harmonic regression (mean + 3 annual harmonics) fitted on 2014-2023 (out of sample for 2024).
"""
import os, subprocess, io
import numpy as np
import pandas as pd

HERE = os.path.dirname(os.path.abspath(__file__))
RAW = os.path.join(HERE, '..', 'data', 'raw')
R_EARTH = 6371.0
# Region: environment variable TEMP_REGION = 'stage1' (default; DESIGN.md A1) or 'plains' (stage 2; DESIGN.md D1).
# BROAD = geographic extraction box (lon0, lon1, lat0, lat1); LON0, LAT0 = centre of the Lambert azimuthal equal-area projection
# (sphere R = 6371 km); DOMAIN = analysis rectangle D in projected km (fixed before any likelihood fit on that region).
REGIONS = {
    'stage1': dict(BROAD=(-100.0, -86.0, 36.0, 46.5), LON0=-93.15, LAT0=41.0, DOMAIN=(-400.0, 400.0, -380.0, 380.0), cache='cache'),
    'plains': dict(BROAD=(-106.0, -82.0, 27.0, 50.0), LON0=-94.5, LAT0=38.5, DOMAIN=(-470.0, 470.0, -870.0, 850.0), cache='cache_plains'),
}
REGION = os.environ.get('TEMP_REGION', 'stage1')
_R = REGIONS[REGION]
BROAD, LON0, LAT0, DOMAIN = _R['BROAD'], _R['LON0'], _R['LAT0'], _R['DOMAIN']
CACHE = os.path.join(RAW, _R['cache'])
AM_HOURS = (6, 7, 8)
ELEMENT = 'TMAX'
CLIM_YEARS = range(2014, 2024)
YEAR = 2024


def stations():
    return pd.read_fwf(os.path.join(RAW, 'ghcnd-stations.txt'), colspecs=[(0, 11), (12, 20), (21, 30), (31, 37), (38, 40), (41, 71)],
                       names=['id', 'lat', 'lon', 'elev', 'state', 'name'])


def laea(lon, lat):
    l, p = np.radians(lon), np.radians(lat)
    l0, p0 = np.radians(LON0), np.radians(LAT0)
    k = np.sqrt(2 / (1 + np.sin(p0) * np.sin(p) + np.cos(p0) * np.cos(p) * np.cos(l - l0)))
    x = R_EARTH * k * np.cos(p) * np.sin(l - l0)
    y = R_EARTH * k * (np.cos(p0) * np.sin(p) - np.sin(p0) * np.cos(p) * np.cos(l - l0))
    return x, y


def broad_ids():
    st = stations()
    m = (st.lon > BROAD[0]) & (st.lon < BROAD[1]) & (st.lat > BROAD[2]) & (st.lat < BROAD[3]) & st.id.str.startswith('US')
    return st[m]


def extract(year):
    """TMAX/TMIN rows for US stations in BROAD, Q-flag blank. Cached as parquet-free csv.gz."""
    os.makedirs(CACHE, exist_ok=True)
    out = os.path.join(CACHE, f'x{year}.csv.gz')
    if not os.path.exists(out):
        ids = os.path.join(CACHE, 'ids.txt')
        if not os.path.exists(ids):          # written once (parallel extraction must not rewrite it while grep reads it)
            broad_ids().id.to_csv(ids, index=False, header=False)
        cmd = f"zcat {RAW}/{year}.csv.gz | grep -F -f {ids} | grep -E ',T(MAX|MIN),' | gzip > {out}"
        subprocess.run(cmd, shell=True, check=True)
    d = pd.read_csv(out, header=None, names=['id', 'date', 'el', 'v', 'm', 'q', 's', 'ot'], dtype={'ot': str, 'q': str, 'm': str, 's': str})
    d = d[d.q.isna()]
    d['hr'] = pd.to_numeric(d.ot.str[:2], errors='coerce')
    return d[['id', 'date', 'el', 'v', 'hr']]


def am_series(years, element=ELEMENT):
    frames = []
    for y in years:
        d = extract(y)
        d = d[(d.el == element) & d.hr.isin(AM_HOURS)]
        frames.append(d[['id', 'date', 'v']])
    d = pd.concat(frames)
    d['t'] = d.v / 10.0
    dt = pd.to_datetime(d.date.astype(str), format='%Y%m%d')
    d['doy'] = dt.dt.dayofyear.values
    d['dfrac'] = (dt.dt.dayofyear.values - 1) / np.where(dt.dt.is_leap_year, 366, 365)
    return d[['id', 'date', 'doy', 'dfrac', 't']]


def harm(dfrac, K=3):
    cols = [np.ones_like(dfrac)]
    for k in range(1, K + 1):
        cols += [np.cos(2 * np.pi * k * dfrac), np.sin(2 * np.pi * k * dfrac)]
    return np.column_stack(cols)


def climatology(element=ELEMENT, min_obs=1500):
    """Per-station harmonic coefficients fitted on CLIM_YEARS (stations with >= min_obs AM observations)."""
    path = os.path.join(CACHE, f'clim_{element}.csv')
    if os.path.exists(path):
        return pd.read_csv(path)
    d = am_series(CLIM_YEARS, element)
    rows = []
    for sid, g in d.groupby('id'):
        if len(g) < min_obs:
            continue
        X = harm(g.dfrac.values)
        b, *_ = np.linalg.lstsq(X, g.t.values, rcond=None)
        r = g.t.values - X @ b
        rows.append([sid, len(g)] + list(b) + [r.std()])
    c = pd.DataFrame(rows, columns=['id', 'nclim'] + [f'b{i}' for i in range(7)] + ['rsd'])
    c.to_csv(path, index=False)
    return c


def anomalies(year=YEAR, element=ELEMENT):
    """Daily anomalies for `year` at stations with a climatology, inside DOMAIN. Columns id, date, x, y, elev, anom."""
    path = os.path.join(CACHE, f'anom_{element}_{year}.csv.gz')
    if os.path.exists(path):
        return pd.read_csv(path)
    c = climatology(element)
    d = am_series([year], element).merge(c, on='id')
    X = harm(d.dfrac.values)
    d['anom'] = d.t.values - np.sum(X * d[[f'b{i}' for i in range(7)]].values, axis=1)
    st = stations()
    d = d.merge(st[['id', 'lat', 'lon', 'elev']], on='id')
    d['x'], d['y'] = laea(d.lon.values, d.lat.values)
    x0, x1, y0, y1 = DOMAIN
    d = d[(d.x > x0) & (d.x < x1) & (d.y > y0) & (d.y < y1)]
    d = d[['id', 'date', 'doy', 'x', 'y', 'lon', 'lat', 'elev', 't', 'anom']].sort_values(['date', 'id'])
    d.to_csv(path, index=False)
    return d


def day(d, date):
    g = d[d.date == date]
    g = g.drop_duplicates('id')
    return g.x.values, g.y.values, g.anom.values, g.id.values


# ------------------------------------------------------------------ quality control (fixed before any likelihood fit)
def station_alignment(a):
    """Per station: correlation over the year of its anomaly with the median of its 8 nearest neighbours on the same day and
    on the days before/after. Stations whose best lag is not 0 report a different 24-h window than their metadata says."""
    from scipy.spatial import cKDTree
    st = a.drop_duplicates('id')[['id', 'x', 'y']].reset_index(drop=True)
    P = st[['x', 'y']].values
    _, nb = cKDTree(P).query(P, 9)
    Z = a.pivot_table(index='date', columns='id', values='anom')[st.id].values
    out = []
    for i in range(len(st)):
        s, m = Z[:, i], np.nanmedian(Z[:, nb[i, 1:]], axis=1)
        c = []
        for lag in (-1, 0, 1):
            ss = s[max(0, -lag):len(s) - max(0, lag)]; mm = m[max(0, lag):len(m) - max(0, -lag)]
            ok = np.isfinite(ss) & np.isfinite(mm)
            c.append(np.corrcoef(ss[ok], mm[ok])[0, 1] if ok.sum() > 30 else np.nan)
        out.append(c)
    r = pd.DataFrame(out, columns=['cm1', 'c0', 'cp1'])
    r['id'] = st.id
    r['nobs'] = np.sum(np.isfinite(Z), axis=0)
    r['keep'] = (r.c0 >= 0.9) & (r.c0 > r.cm1) & (r.c0 > r.cp1) & (r.nobs >= 60)
    return r


def clean(year=YEAR, element=ELEMENT, k=5.0):
    """Anomalies after QC: (1) drop stations failing station_alignment; (2) on each day drop observations whose difference from
    the median of their 8 nearest neighbours exceeds k robust SDs (1.4826 MAD over the day's stations)."""
    path = os.path.join(CACHE, f'clean_{element}_{year}.csv.gz')
    if os.path.exists(path):
        return pd.read_csv(path)
    from scipy.spatial import cKDTree
    a = anomalies(year, element).drop_duplicates(['id', 'date'])
    r = station_alignment(a)
    r.to_csv(os.path.join(CACHE, f'alignment_{element}_{year}.csv'), index=False)
    a = a[a.id.isin(r.id[r.keep])]
    keep = []
    for dt, g in a.groupby('date'):
        P = g[['x', 'y']].values
        _, nb = cKDTree(P).query(P, 9)
        z = g.anom.values
        dev = z - np.median(z[nb[:, 1:]], axis=1)
        s = 1.4826 * np.median(np.abs(dev - np.median(dev)))
        keep.append(np.abs(dev) <= k * s)
    a = a[np.concatenate(keep)]
    a.to_csv(path, index=False)
    return a
