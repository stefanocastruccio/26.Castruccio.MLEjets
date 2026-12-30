"""Stage 2 summaries (DESIGN.md D4-D6) from the checkpoints of run2.py: tables in out/plains_summary.log, per-replicate tables
out/plains_real.csv.gz, out/plains_sim.csv.gz, and the candidate figure out/plains_figure.pdf.
Usage: python3 summarise2.py [--partial]   (--partial: use whatever checkpoints exist, for monitoring)"""
import os, sys, glob, pickle, json
os.environ['TEMP_REGION'] = 'plains'
import numpy as np, pandas as pd
import data
OUT = os.path.join(data.HERE, '..', 'out')
CK = os.path.join(data.RAW, 'run_plains')
FRACS = (16, 8, 4, 2, 1)
fx = json.load(open(os.path.join(OUT, 'plains_fixed.json')))
NU = fx['nu']
x0, x1, y0, y1 = data.DOMAIN
AREA = (x1 - x0) * (y1 - y0)
rng = np.random.default_rng(0)
B = 1000
L = []
P = lines_append = L.append


def rsd(v):
    v = np.asarray(v)
    return 1.4826 * np.median(np.abs(v - np.median(v)))


def load(kind):
    pat = '*_real.pkl' if kind == 'real' else '*_sim*.pkl'
    return [pickle.load(open(f, 'rb')) for f in sorted(glob.glob(os.path.join(CK, pat)))]


def contrast_vars(m, kappa):
    """Per design s (index in FRACS): finite-sample V, alpha-fixed V, asymptotic V for log phi and s2e; and the contrast
    variances of log phi with design 1 (last) under: efficiency identity (finite, alpha-fixed), linearised Gaussian, sandwich."""
    I, G, H = m['I'], m['G'], m['H']
    k = len(I)
    Ii = [np.linalg.inv(x) for x in I]
    It = [np.linalg.inv(x[np.ix_([0, 2], [0, 2])]) for x in I]
    out = {}
    K = G + kappa / 4 * H
    for s in range(k):
        out[s] = dict(Vf=Ii[s][0, 0], Vt=It[s][0, 0], Va=1 / m['Iasym'][s], Vef=Ii[s][2, 2], Vet=It[s][1, 1],
                      Vsand=(Ii[s] @ K[3*s:3*s+3, 3*s:3*s+3] @ Ii[s])[0, 0])
    f = k - 1
    for s in range(k - 1):
        def cv(KK, inv):
            a = inv[s] @ KK[3*s:3*s+3, 3*s:3*s+3] @ inv[s]
            b = inv[f] @ KK[3*f:3*f+3, 3*f:3*f+3] @ inv[f]
            c = inv[s] @ KK[3*s:3*s+3, 3*f:3*f+3] @ inv[f]
            return a + b - c - c.T
        out[s].update(Clin=cv(G, Ii)[0, 0], Csand=cv(K, Ii)[0, 0], Celin=cv(G, Ii)[2, 2], Cesand=cv(K, Ii)[2, 2])
    return out


def table(recs):
    rows = []
    for r in recs:
        F, m = r['fit'], r['mom']
        cvv = contrast_vars(m, r['kurt'])
        row = dict(date=r['date'], sim=r['sim'], kurt=r['kurt'])
        for j, s in enumerate(FRACS):
            f = F[s]
            row.update({f'T{s}': f['lphi'], f'la{s}': f['la'], f'ls2{s}': f['ls2'], f'e{s}': f['s2e'], f'ab{s}': f['abound'],
                        f'n{s}': m['n'][j], f'Nn{s}': m['Nn'][j], f'Ns{s}': m['Nsamp'][j]})
            row.update({f'{k}{s}': v for k, v in cvv[j].items()})
            for k in ('a', 'f'):
                q = r['qv'][s][k]
                row.update({f'q{k}{s}': q['lq'], f'q{k}sd{s}': q['sdlq'], f'q{k}E{s}': np.log(q['Eq']) if q['Eq'] > 0 else np.nan,
                            f'q{k}nk{s}': q['nk']})
            if 'nufree' in r:
                row[f'nu{s}'] = r['nufree'][s]['nu']; row[f'nub{s}'] = r['nufree'][s]['nubound']
        for h in ('W', 'E', 'S', 'N'):
            row.update({f'h{h}': r['halves'][h][0], f'h{h}Vf': r['halves'][h][1], f'h{h}Vt': r['halves'][h][2]})
        if 'truth' in r:
            row.update(tlphi=r['truth']['lphi'], ts2e=r['truth']['s2e'], tla=r['truth']['la'])
        rows.append(row)
    return pd.DataFrame(rows)


def boot_days(fun, df, B=B):
    """Bootstrap over days: resample dates; all replicates of a picked date enter."""
    u = df.date.unique()
    groups = {d: np.where(df.date.values == d)[0] for d in u}
    vals = []
    for _ in range(B):
        ix = np.concatenate([groups[d] for d in rng.choice(u, len(u))])
        vals.append(fun(df.iloc[ix]))
    return np.nanpercentile(np.array(vals, float), [2.5, 97.5], axis=0)


def ratio(df, s, ref):
    d = df[f'T{s}'] - df['T1']
    if ref in ('Vf', 'Vt'):
        V = df[f'{ref}{s}'] - df[f'{ref}1']
    else:
        V = df[f'{ref}{s}']
    return d.std() / np.sqrt(np.maximum(V, 1e-12).mean())


def calib(real, sim):
    P('## Calibration of nested contrasts of log phi-hat: SD(T_s - T_1) / sqrt(mean predicted variance) [95% bootstrap over days]; '
      'coverage P(|z| < 1.96); mean z')
    P('refs: Vf = finite-sample V_s - V_1 (primary); Vt = alpha-fixed V_s - V_1; Clin = linearised Gaussian contrast variance '
      '(no efficiency identity); Csand = sandwich (kurtosis of the day\'s innovations)')
    rows = []
    for s in (16, 8, 4, 2):
        for ref in ('Vf', 'Vt', 'Clin', 'Csand'):
            out = {}
            for tag, df in (('real', real), ('sim', sim)):
                d = df[f'T{s}'] - df['T1']
                V = (df[f'{ref}{s}'] - df[f'{ref}1']) if ref in ('Vf', 'Vt') else df[f'{ref}{s}']
                V = np.maximum(V, 1e-12)
                z = d / np.sqrt(V)
                r = ratio(df, s, ref)
                ci = boot_days(lambda g: ratio(g, s, ref), df)
                out[tag] = (r, ci, np.mean(np.abs(z) < 1.96), z.mean(), rsd(d) / np.sqrt(V.mean()))
            rr = out['real'][0] / out['sim'][0]
            # paired bootstrap of real/sim ratio over days
            dates = real.date.unique()
            gr = {d: np.where(real.date.values == d)[0] for d in dates}
            gs = {d: np.where(sim.date.values == d)[0] for d in dates}
            vals = []
            for _ in range(B):
                pick = rng.choice(dates, len(dates))
                ir = np.concatenate([gr[d] for d in pick]); i_s = np.concatenate([gs[d] for d in pick if d in gs])
                vals.append(ratio(real.iloc[ir], s, ref) / ratio(sim.iloc[i_s], s, ref))
            cr = np.percentile(vals, [2.5, 97.5])
            rows.append(dict(s=s, n=int(real[f'n{s}'].mean()), ref=ref,
                             real=f'{out["real"][0]:.2f} [{out["real"][1][0]:.2f},{out["real"][1][1]:.2f}]',
                             real_cov=round(out['real'][2], 3), real_mz=round(out['real'][3], 2), real_robust=round(out['real'][4], 2),
                             sim=f'{out["sim"][0]:.2f} [{out["sim"][1][0]:.2f},{out["sim"][1][1]:.2f}]',
                             sim_cov=round(out['sim'][2], 3), sim_mz=round(out['sim'][3], 2), sim_robust=round(out['sim'][4], 2),
                             real_over_sim=f'{rr:.2f} [{cr[0]:.2f},{cr[1]:.2f}]'))
    t = pd.DataFrame(rows)
    P(t.to_string(index=False))
    return t


def calib_s2e(real, sim):
    P('## Calibration of nested contrasts of s2e-hat on the s2e scale: SD(e_s - e_1) / sqrt(mean pred); coverage; '
      'collapsed nugget (s2e-hat < 0.01) fraction')
    rows = []
    for s in (16, 8, 4, 2):
        row = dict(s=s)
        for tag, df in (('real', real), ('sim', sim)):
            d = df[f'e{s}'] - df['e1']
            for ref, V in (('fin', df[f'Vef{s}'] - df['Vef1']), ('afix', df[f'Vet{s}'] - df['Vet1']), ('sand', df[f'Cesand{s}'])):
                V = np.maximum(V, 1e-12)
                row[f'{tag}_{ref}'] = round(d.std() / np.sqrt(V.mean()), 2)
                if ref == 'fin':
                    row[f'{tag}_cov'] = round(np.mean(np.abs(d / np.sqrt(V)) < 1.96), 3)
                    row[f'{tag}_robust'] = round(rsd(d) / np.sqrt(V.mean()), 2)
            row[f'{tag}_collapsed'] = round(np.mean(df[f'e{s}'] < 0.01), 3)
        rows.append(row)
    P(pd.DataFrame(rows).to_string(index=False))
    P('collapsed nugget at full density: real %.3f, sim %.3f' % (np.mean(real.e1 < 0.01), np.mean(sim.e1 < 0.01)))


def regime(real, sim):
    P('## Regime and standard errors of log phi-hat (medians over days; real fits)')
    rows = []
    for s in FRACS:
        err = sim[f'T{s}'] - sim['tlphi']
        ci = boot_days(lambda g: (g[f'T{s}'] - g['tlphi']).std(), sim)
        rows.append(dict(s=s, n=round(real[f'n{s}'].mean()), SE_asym=np.sqrt(real[f'Va{s}']).median(), SE_afix=np.sqrt(real[f'Vt{s}']).median(),
                         SE_fin=np.sqrt(real[f'Vf{s}']).median(), SE_sand=np.sqrt(real[f'Vsand{s}']).median(),
                         sim_SD_err=err.std(), sim_SD_err_ci=f'[{ci[0]:.3f},{ci[1]:.3f}]', sim_robust=rsd(err), sim_bias=err.mean(),
                         sim_SE_fin=np.sqrt(sim[f'Vf{s}']).median(), sqrt2n=np.sqrt(2 / real[f'n{s}'].mean()),
                         Nn_over_Nyq=np.median(real[f'Nn{s}'] / real[f'Ns{s}']), s2e=real[f'e{s}'].median(),
                         abound=real[f'ab{s}'].mean(), sim_abound=sim[f'ab{s}'].mean()))
    t = pd.DataFrame(rows)
    P(t.round(3).to_string(index=False))
    P(f'|D| alpha-hat^2 at full density (real): median {np.median(AREA * np.exp(2 * real.la1)):.1f}, IQR '
      f'{np.quantile(AREA * np.exp(2 * real.la1), .25):.1f}-{np.quantile(AREA * np.exp(2 * real.la1), .75):.1f} (stage 1 median: 1.8)')
    for nm, col in (('asymptotic', 'Va'), ('alpha-fixed', 'Vt'), ('finite-sample', 'Vf')):
        v = [real[f'{col}{s}'].median() for s in FRACS]
        nn = [real[f'n{s}'].mean() for s in FRACS]
        sl = [np.log(v[i] / v[i + 1]) / np.log(nn[i + 1] / nn[i]) for i in range(4)]
        P(f'  local exponent of the {nm} variance between consecutive designs: ' + ' '.join(f'{x:.2f}' for x in sl))
    v = [(sim[f'T{s}'] - sim['tlphi']).var() for s in FRACS]
    nn = [sim[f'n{s}'].mean() for s in FRACS]
    P('  local exponent of the simulated error variance: ' + ' '.join(f'{np.log(v[i]/v[i+1])/np.log(nn[i+1]/nn[i]):.2f}' for i in range(4)))
    P(f'  Theorem 4 asymptotic exponent of the variance: d/(2 beta) = {2/(2*(NU+1)):.2f}; without noise: 1')
    return t


def fit_r(df):
    """r in Var(T_s - T_1) = c (n_s^-r - n_1^-r), least squares on log variances over the four contrasts."""
    v = np.array([np.var(df[f'T{s}'] - df['T1']) for s in (16, 8, 4, 2)])
    n = np.array([df[f'n{s}'].mean() for s in (16, 8, 4, 2)]); n1 = df['n1'].mean()
    rs = np.linspace(0.02, 3, 300)
    best = None
    for r in rs:
        g = n ** -r - n1 ** -r
        lc = np.mean(np.log(v) - np.log(g))
        sse = np.sum((np.log(v) - lc - np.log(g)) ** 2)
        if best is None or sse < best[0]:
            best = (sse, r)
    return best[1]


def rate(real, sim):
    P('## Empirical rate exponent r of Var(T_s - T_1) = c (n_s^-r - n_1^-r), four contrasts (n 37..587) [bootstrap over days]')
    for tag, df in (('real', real), ('sim', sim)):
        r = fit_r(df); ci = boot_days(fit_r, df, B=400)
        P(f'  {tag}: r = {r:.2f} [{ci[0]:.2f},{ci[1]:.2f}]')
    v = [(sim[f'T{s}'] - sim['tlphi']).var() for s in FRACS]
    nn = np.array([sim[f'n{s}'].mean() for s in FRACS])
    b = np.polyfit(np.log(nn), np.log(v), 1)
    ci = boot_days(lambda g: np.polyfit(np.log(nn), np.log([(g[f'T{s}'] - g['tlphi']).var() for s in FRACS]), 1)[0], sim, B=400)
    P(f'  sim, truth-based: slope of log Var(T_s - truth) on log n = {-b[0]:.2f} [{-ci[1]:.2f},{-ci[0]:.2f}]')
    for nm, col in (('asymptotic', 'Va'), ('alpha-fixed', 'Vt'), ('finite-sample', 'Vf')):
        b = np.polyfit(np.log(nn), np.log([real[f'{col}{s}'].median() for s in FRACS]), 1)
        P(f'  model-based slope over 37..587, {nm}: {-b[0]:.2f}')


def mlqv(real, sim):
    P('## ML vs quadrature estimators')
    P('simulation (truth known): SD and mean of the error of log phi-hat; SD ratio q/ML [bootstrap]; Hausman check '
      'Var(q - T_1) vs Var(q) - Var(T_1); exact Gaussian predictions (median SD, mean predicted bias)')
    rows = []
    for s in FRACS:
        e_ml = sim[f'T{s}'] - sim['tlphi']
        row = dict(s=s, n=round(sim[f'n{s}'].mean()), ML_SD=e_ml.std(), ML_bias=e_ml.mean())
        for k in ('a', 'f'):
            e = sim[f'q{k}{s}'] - sim['tlphi']
            ci = boot_days(lambda g: (g[f'q{k}{s}'] - g['tlphi']).std() / (g[f'T{s}'] - g['tlphi']).std(), sim, B=400)
            row.update({f'q{k}_nK': int(sim[f'q{k}nk{s}'].median()), f'q{k}_SD': e.std(), f'q{k}_SDpred': sim[f'q{k}sd{s}'].median(),
                        f'q{k}_bias': e.mean(), f'q{k}_biaspred': (sim[f'q{k}E{s}'] - sim['tlphi']).mean(),
                        f'q{k}/ML': f'{e.std()/e_ml.std():.2f} [{ci[0]:.2f},{ci[1]:.2f}]'})
            if s == 1:
                row[f'q{k}_Hausman'] = f'{(sim[f"q{k}1"] - sim["T1"]).var():.3f} vs {e.var() - e_ml.var():.3f}'
        rows.append(row)
    P(pd.DataFrame(rows).round(3).to_string(index=False))
    P('real vs simulation: contrasts with T_1 (full-density ML); implied efficiency e = V_1/(V_1 + Var(q - T_1)), V_1 finite-sample; '
      'in the simulation also the true efficiency Var(T_1 - truth)/Var(q - truth)')
    rows = []
    for s in FRACS:
        for k in ('a', 'f'):
            row = dict(s=s, q=k)
            for tag, df in (('real', real), ('sim', sim)):
                d = df[f'q{k}{s}'] - df['T1']
                eff = lambda g: g.Vf1.mean() / (g.Vf1.mean() + np.var(g[f'q{k}{s}'] - g['T1']))
                ci = boot_days(eff, df, B=400)
                row.update({f'{tag}_SD': round(d.std(), 3), f'{tag}_mean': round(d.mean(), 3),
                            f'{tag}_meanpred': round((df[f'q{k}E{s}'] - df['T1']).mean(), 3),
                            f'{tag}_eff': f'{eff(df):.3f} [{ci[0]:.3f},{ci[1]:.3f}]'})
            row['sim_true_eff'] = round((sim['T1'] - sim['tlphi']).var() / (sim[f'q{k}{s}'] - sim['tlphi']).var(), 3)
            row['real/sim SD'] = round(row['real_SD'] / row['sim_SD'], 2)
            rows.append(row)
    P(pd.DataFrame(rows).to_string(index=False))


def nuis(real, sim):
    P('## sigma^2, alpha across days; nu free by density (real: all days; simulation: replicate 0, truth nu = %.1f)' % NU)
    for s in FRACS:
        P(f's={s:2d}: SD over days log alpha {real[f"la{s}"].std():.2f} (sim {sim[f"la{s}"].std():.2f}), log sigma^2 '
          f'{real[f"ls2{s}"].std():.2f}; corr {np.corrcoef(real[f"ls2{s}"], real[f"la{s}"])[0,1]:+.2f} (sim '
          f'{np.corrcoef(sim[f"ls2{s}"], sim[f"la{s}"])[0,1]:+.2f}); alpha at bound real {real[f"ab{s}"].mean():.2f} sim '
          f'{sim[f"ab{s}"].mean():.2f}; median range real {np.exp(-real[f"la{s}"]).median():.0f} km sim {np.exp(-sim[f"la{s}"]).median():.0f} km')
    s0 = sim[sim.sim == 0]
    rows = []
    for s in FRACS:
        rows.append(dict(s=s, real_med=real[f'nu{s}'].median(), real_iqr=f'{real[f"nu{s}"].quantile(.25):.2f}-{real[f"nu{s}"].quantile(.75):.2f}',
                         real_bound=real[f'nub{s}'].mean(), sim_med=s0[f'nu{s}'].median(),
                         sim_iqr=f'{s0[f"nu{s}"].quantile(.25):.2f}-{s0[f"nu{s}"].quantile(.75):.2f}', sim_bound=s0[f'nub{s}'].mean()))
    P(pd.DataFrame(rows).round(2).to_string(index=False))
    for s in (16, 4):
        fr = lambda g: np.median(g[f'nu{s}'] - g['nu1'])
        cr, cs = boot_days(fr, real, B=400), boot_days(fr, s0, B=400)
        P(f'  median within-day change nu_{s} - nu_1: real {fr(real):+.2f} [{cr[0]:+.2f},{cr[1]:+.2f}], sim {fr(s0):+.2f} [{cs[0]:+.2f},{cs[1]:+.2f}]')


def diag(real, sim):
    P('## Diagnostics')
    P(f'innovation excess kurtosis: real median {real['kurt'].median():.2f} (IQR {real['kurt'].quantile(.25):.2f}-{real['kurt'].quantile(.75):.2f}); '
      f'sim median {sim['kurt'].median():.2f} (IQR {sim['kurt'].quantile(.25):.2f}-{sim['kurt'].quantile(.75):.2f})')
    for a_, b_ in (('W', 'E'), ('S', 'N')):
        for ref in ('Vf', 'Vt'):
            zr = (real[f'h{a_}'] - real[f'h{b_}']) / np.sqrt(real[f'h{a_}{ref}'] + real[f'h{b_}{ref}'])
            zs = (sim[f'h{a_}'] - sim[f'h{b_}']) / np.sqrt(sim[f'h{a_}{ref}'] + sim[f'h{b_}{ref}'])
            P(f'halves {a_}-{b_} [{ref}]: real SD z {zr.std():.2f} (robust {rsd(zr):.2f}), mean z {zr.mean():+.2f}, |z|>3 {np.mean(np.abs(zr) > 3):.2f}; '
              f'sim SD z {zs.std():.2f} (robust {rsd(zs):.2f}), mean z {zs.mean():+.2f}, |z|>3 {np.mean(np.abs(zs) > 3):.2f}')
    real = real.copy(); real['month'] = real.date.astype(str).str[4:6].astype(int)
    P('real contrast T_4 - T_1 by season, SD / finite-sample pred: ' + ', '.join(
        f'{nm} {((g.T4 - g.T1).std() / np.sqrt((g.Vf4 - g.Vf1).mean())):.2f}' for nm, g in
        (('DJF', real[real.month.isin([12, 1, 2])]), ('MAM', real[real.month.isin([3, 4, 5])]),
         ('JJA', real[real.month.isin([6, 7, 8])]), ('SON', real[real.month.isin([9, 10, 11])]))))


def figure(real, sim, path):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.ticker import NullFormatter
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.4))
    n = np.array([real[f'n{s}'].mean() for s in FRACS])
    a0 = ax[0]
    for col, lab, ls in (('Va', 'asymptotic (Thm 4)', ':'), ('Vt', 'exact, range fixed', '--'), ('Vf', 'exact, range estimated', '-')):
        a0.plot(n, [np.sqrt(real[f'{col}{s}'].median()) for s in FRACS], ls, color='0.3', lw=1.2, label=f'SE {lab}')
    a0.plot(n, np.sqrt(2 / n), color='0.7', lw=1, label='(2/n)$^{1/2}$')
    sd = lambda g, c: (g[c] - g['tlphi']).std()
    for c, lab, mk, colr in (('T', 'ML', 'o', 'C0'), ('qa', 'QV, proved band', 's', 'C3'), ('qf', 'QV, station band', '^', 'C1')):
        y = [sd(sim, f'{c}{s}') for s in FRACS]
        ci = np.array([boot_days(lambda g: sd(g, f'{c}{s}'), sim, B=200) for s in FRACS])
        a0.errorbar(n, y, yerr=[np.array(y) - ci[:, 0], ci[:, 1] - np.array(y)], fmt=mk, color=colr, ms=5, capsize=2,
                    label=f'{lab}: SD of error (simulation)')
    # real: SD implied by the contrasts, (Var(T_s - T_1) + V_1)^{1/2}
    yr = [np.sqrt((real[f'T{s}'] - real['T1']).var() + real['Vf1'].mean()) for s in FRACS[:-1]]
    a0.plot(n[:-1], yr, 'D', mfc='none', color='k', ms=6, label='ML real: (Var$(T_s-T_1)$+$V_1$)$^{1/2}$')
    a0.set_xscale('log'); a0.set_yscale('log'); a0.set_xlabel('stations per day, n'); a0.set_ylabel('SD of log $\\phi$-hat')
    a0.set_xticks(n); a0.set_xticklabels([f'{v:.0f}' for v in n]); a0.xaxis.set_minor_formatter(NullFormatter())
    a0.legend(fontsize=6.5, loc='lower left')
    a0.set_title('(a) standard errors and rate', fontsize=10)
    a1 = ax[1]
    ns = n[:-1]
    off = {'real': 0.97, 'sim': 1.03}
    for tag, df, colr in (('real', real, 'k'), ('sim', sim, 'C0')):
        for ref, mk, lab in (('Vf', 'o', 'range estimated'), ('Vt', 's', 'range fixed'), ('Csand', 'D', 'sandwich')):
            if tag == 'sim' and ref == 'Csand':
                continue
            y = [ratio(df, s, ref) for s in (16, 8, 4, 2)]
            ci = np.array([boot_days(lambda g: ratio(g, s, ref), df, B=200) for s in (16, 8, 4, 2)])
            a1.errorbar(ns * off[tag] * (1 + 0.02 * ('Vf', 'Vt', 'Csand').index(ref)), y,
                        yerr=[np.array(y) - ci[:, 0], ci[:, 1] - np.array(y)], fmt=mk, color=colr,
                        mfc=colr if tag == 'sim' else 'none', capsize=2, ms=5, label=f'{tag}, {lab}')
    a1.axhspan(0.8, 1.2, color='0.9'); a1.axhline(1, color='0.5', lw=0.8)
    a1.set_xscale('log'); a1.set_yscale('log'); a1.set_xticks(ns); a1.set_xticklabels([f'{v:.0f}' for v in ns])
    a1.xaxis.set_minor_formatter(NullFormatter()); a1.yaxis.set_minor_formatter(NullFormatter())
    a1.set_yticks([0.5, 0.8, 1, 1.25, 2, 3]); a1.set_yticklabels(['0.5', '0.8', '1', '1.25', '2', '3'])
    a1.set_xlabel('stations in the thinned design, $n_s$ (contrast with n = %.0f)' % n[-1])
    a1.set_ylabel('SD($T_s-T_1$) / predicted SD'); a1.legend(fontsize=6.5); a1.set_title('(b) calibration of nested contrasts', fontsize=10)
    plt.tight_layout(); plt.savefig(path); plt.close()


if __name__ == '__main__':
    partial = '--partial' in sys.argv
    R, S = load('real'), load('sim')
    real, sim = table(R), table(S)
    if partial:
        sim = sim[sim.date.isin(real.date)]
    P(f'# Stage 2 (plains): nu = {NU}, alpha_b = {fx["alpha_b"]:.5f} /km; real days {len(real)}, simulated replicates {len(sim)} '
      f'({sim.date.nunique()} days)' + (' [PARTIAL]' if partial else ''))
    regime(real, sim)
    calib(real, sim)
    calib_s2e(real, sim)
    rate(real, sim)
    mlqv(real, sim)
    nuis(real, sim)
    diag(real, sim)
    tag = '_partial' if partial else ''
    open(os.path.join(OUT, f'plains_summary{tag}.log'), 'w').write('\n'.join(L) + '\n')
    print('\n'.join(L))
    if not partial:
        real.to_csv(os.path.join(OUT, 'plains_real.csv.gz'), index=False, float_format='%.5g')
        sim.to_csv(os.path.join(OUT, 'plains_sim.csv.gz'), index=False, float_format='%.5g')
    figure(real, sim, os.path.join(OUT, f'plains_figure{tag}.pdf'))
