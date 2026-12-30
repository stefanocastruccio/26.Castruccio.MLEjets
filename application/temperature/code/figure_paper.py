"""Paper figure for the temperature application (paper/figures/temperature_plains.pdf), from the per-replicate tables
written by summarise2.py (out/plains_real.csv.gz, out/plains_sim.csv.gz). Same computations as summarise2.figure, fewer elements:
(a) SD of the error of log phi-hat in the simulation for ML and the two quadrature (QV) estimators, with the exact standard
error (range estimated) at the real fits; (b) SD of the error of the ML estimates of log phi (jet coordinate), log range and
log variance (nuisance) in the simulation. The calibration panel moved to the supplement (summarise2.figure). Bars: 95% bootstrap intervals over days.
Usage: python3 figure_paper.py [output.pdf]"""
import os, sys
import numpy as np, pandas as pd
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import NullLocator, FixedLocator

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, '..', 'out')
PAPER = os.path.join(HERE, '..', '..', '..', 'paper', 'figures', 'temperature_plains.pdf')
FRACS = (16, 8, 4, 2, 1)
B = 1000
rng = np.random.default_rng(0)

ML = '#1f5fa8'            # maximum likelihood (both panels)
QVA, QVS = '#b2182b', '#e08214'   # quadrature estimators: proved band, station band
REF = '0.35'              # theory line
REAL = 'k'
NUIS1, NUIS2 = '0.5', '0.5'   # nuisance: log range, log variance


def boot_days(fun, df, B=B):
    """Bootstrap over days: resample dates; all replicates of a picked date enter (as in summarise2.py)."""
    u = df.date.unique()
    groups = {d: np.where(df.date.values == d)[0] for d in u}
    vals = [fun(df.iloc[np.concatenate([groups[d] for d in rng.choice(u, len(u))])]) for _ in range(B)]
    return np.nanpercentile(np.array(vals, float), [2.5, 97.5], axis=0)


def ratio(df, s):
    """SD(T_s - T_1) / sqrt(mean(V_s - V_1)), V from the exact information with the range estimated (summarise2.ratio, 'Vf')."""
    d = df[f'T{s}'] - df['T1']
    V = np.maximum(df[f'Vf{s}'] - df['Vf1'], 1e-12)
    return d.std() / np.sqrt(V.mean())


def sd_err(g, c):
    return (g[c] - g['tlphi']).std()


def load_nonugget():
    """Errors of log phi-hat without measurement error, one row per (day, realisation, design)."""
    import tarfile, io, pickle
    rows = []
    with tarfile.open(os.path.join(OUT, 'run_nonugget.tgz')) as t:
        for m in t.getmembers():
            if not m.name.endswith('.pkl'):
                continue
            r = pickle.load(io.BytesIO(t.extractfile(m).read()))
            tr = r['truth']['lphi']
            for o in r['sims']:
                for s in FRACS:
                    rows.append(dict(date=r['date'], s=s, ml=o[s]['ml']['lphi'] - tr, qa=o[s]['qa'] - tr,
                                     qf=o[s]['qf'] - tr, se=r['se'][s]))
    return pd.DataFrame(rows)


def main(path):
    real = pd.read_csv(os.path.join(OUT, 'plains_real.csv.gz'))
    sim = pd.read_csv(os.path.join(OUT, 'plains_sim.csv.gz'))
    n = np.array([real[f'n{s}'].mean() for s in FRACS])

    plt.rcParams.update({'font.size': 9, 'axes.labelsize': 9, 'axes.titlesize': 9.5, 'xtick.labelsize': 8, 'ytick.labelsize': 8,
                         'axes.spines.top': False, 'axes.spines.right': False, 'mathtext.fontset': 'dejavusans',
                         'pdf.fonttype': 42, 'axes.linewidth': 0.7})
    fig, (a1, a0) = plt.subplots(1, 2, figsize=(6.5, 2.85), gridspec_kw=dict(width_ratios=[1.0, 1.3]))

    # (b) precision against n, WITHOUT measurement error (setting of cor:quad): out/run_nonugget.tgz (nonugget.py)
    nn = load_nonugget()
    se = np.array([np.median(nn.loc[nn.s == s].groupby('date').se.first()) for s in FRACS])
    a0.plot(n, se, '--', color=REF, lw=1.1, zorder=1)
    ends = {}
    for c, lab, mk, colr in (('ml', 'maximum likelihood', 'o', ML), ('qa', 'spectral, narrow', 's', QVA),
                             ('qf', 'spectral, wide', '^', QVS)):
        y = np.array([nn.loc[nn.s == s, c].std() for s in FRACS])
        ci = np.array([boot_days(lambda g: g[c].std(), nn.loc[nn.s == s]) for s in FRACS])
        a0.plot(n, y, '-', color=colr, lw=1.1, zorder=2)
        a0.errorbar(n, y, yerr=[y - ci[:, 0], ci[:, 1] - y], fmt=mk, color=colr, mfc=colr, ms=4, capsize=0, elinewidth=1,
                    zorder=3)
        ends[lab] = (y[-1], colr)
    xl = n[-1] * 1.13
    for lab, (yv, colr) in ends.items():
        dy = 1.0
        a0.text(xl, yv * dy, lab, color=colr, va='center', ha='left', fontsize=8)
    a0.text(n[0] * 0.97, se[0] / 1.5, 'theory', color=REF, va='top', ha='left', fontsize=8)
    a0.set_xscale('log'); a0.set_yscale('log')
    a0.set_xlim(30, 700); a0.set_ylim(0.045, 1.3)
    a0.xaxis.set_major_locator(FixedLocator(n)); a0.set_xticklabels([f'{v:.0f}' for v in n])
    a0.xaxis.set_minor_locator(NullLocator())
    yt = [0.05, 0.1, 0.2, 0.5, 1.0]
    a0.yaxis.set_major_locator(FixedLocator(yt)); a0.set_yticklabels([f'{v:g}' for v in yt]); a0.yaxis.set_minor_locator(NullLocator())
    a0.set_xlabel('stations per day, $n$'); a0.set_ylabel(r'SD of $\log\hat\phi$ across days')
    a0.set_title('(b) Estimator comparison', loc='left')

    # (b) what is learned: error of the jet coordinate against the nuisance, in the simulation (truth known)
    sim = sim.assign(**{f'ls2{s}': sim[f'T{s}'] - 2 * sim[f'la{s}'] for s in FRACS}, tls2=sim.tlphi - 2 * sim.tla)
    for c, t, lab, mk, colr in (('la', 'tla', r'$\log\alpha$', 's', NUIS1), ('ls2', 'tls2', r'$\log\sigma^2$', 's', NUIS1),
                                ('T', 'tlphi', r'$\log(\sigma^2\alpha^2)$', 'o', ML)):
        f = (lambda s_, c=c, t=t: (lambda g: (g[f'{c}{s_}'] - g[t]).std()))
        y = np.array([f(s_)(sim) for s_ in FRACS])
        ci = np.array([boot_days(f(s_), sim) for s_ in FRACS])
        nuis = colr != ML
        a1.plot(n, y, '--' if nuis else '-', color=colr, lw=1.1, zorder=2)
        a1.errorbar(n, y, yerr=[y - ci[:, 0], ci[:, 1] - y], fmt=mk, color=colr, mfc='white' if nuis else colr, mew=1, ms=4,
                    capsize=0, elinewidth=1, zorder=3)
        a1.text(n[-1] * 1.13, y[-1], lab, color=colr, va='center', ha='left', fontsize=8)
    a1.set_xscale('log'); a1.set_yscale('log')
    a1.set_xlim(30, 700); a1.set_ylim(0.17, 3.2)
    a1.xaxis.set_major_locator(FixedLocator(n)); a1.set_xticklabels([f'{v:.0f}' for v in n])
    a1.xaxis.set_minor_locator(NullLocator())
    yt = [0.2, 0.3, 0.5, 1.0, 2.0, 3.0]
    a1.yaxis.set_major_locator(FixedLocator(yt)); a1.set_yticklabels([f'{v:g}' for v in yt]); a1.yaxis.set_minor_locator(NullLocator())
    a1.set_xlabel('stations per day, $n$'); a1.set_ylabel('SD across days')
    a1.set_title('(a) Only the jet is learned', loc='left')

    fig.tight_layout(w_pad=1.5)
    fig.savefig(path)
    plt.close(fig)


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else PAPER)
