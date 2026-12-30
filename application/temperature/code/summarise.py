"""Summaries of the pilot (DESIGN.md A4): calibration of nested contrasts, rate, ML vs QV, sigma^2/alpha, diagnostics.
Usage: python3 summarise.py NU  -> out/pilot_nu{NU}.log"""
import numpy as np, pandas as pd, pickle, os, sys
import data
OUT = os.path.join(data.HERE, '..', 'out')
NU = float(sys.argv[1]) if len(sys.argv) > 1 else 1.0
R = pickle.load(open(os.path.join(OUT, f'pilot_real_nu{NU}.pkl'), 'rb'))
S = pickle.load(open(os.path.join(OUT, f'pilot_sim_nu{NU}.pkl'), 'rb'))
rng = np.random.default_rng(0)
lines = []
P = lines.append


def rsd(v):
    return 1.4826 * np.median(np.abs(v - np.median(v)))


def boot(fun, groups, B=2000):
    """Bootstrap over days (groups: array of day labels per row)."""
    u = np.unique(groups)
    vals = []
    for _ in range(B):
        pick = rng.choice(u, len(u))
        ix = np.concatenate([np.where(groups == g)[0] for g in pick])
        vals.append(fun(ix))
    return np.percentile(vals, [2.5, 97.5])


def table(recs, label):
    rows = []
    for r in recs:
        F, I = r['fit'], r['info']
        row = dict(date=r['date'], sim=r['sim'], kurt=r['kurt'])
        for s in (4, 2, 1):
            row.update({f'T{s}': F[s]['lphi'], f'la{s}': F[s]['la'], f'ls2{s}': F[s]['ls2'], f's2e{s}': F[s]['s2e'],
                        f'ab{s}': F[s]['abound'], f'gb{s}': F[s]['gbound'], f'n{s}': I[s]['n'], f'V{s}': I[s]['Vlphi'],
                        f'Vf{s}': I[s]['Vlphi_full'], f'Ve{s}': I[s]['Vs2e'], f'Vla{s}': I[s]['Vla_full'], f'Nn{s}': I[s]['Nn'],
                        f'Ns{s}': I[s]['Nsamp']})
            if 'qv' in r:
                for k in ('a', 'f'):
                    q = r['qv'][s][k]
                    row.update({f'q{k}{s}': q['lq'], f'q{k}sd{s}': q['sdlq'], f'q{k}E{s}': np.log(q['Eq']), f'q{k}nk{s}': q['nk']})
        if 'truth' in r:
            row['truth'] = r['truth']['lphi']
        rows.append(row)
    return pd.DataFrame(rows)


def calib(df, tag):
    P(f'--- {tag}: nested contrasts of log phi-hat (days/reps = {len(df)})')
    g = df.date.values
    for s in (4, 2):
        d = df[f'T{s}'] - df['T1']
        for vname, V in (('theory', df[f'V{s}'] - df['V1']), ('full', df[f'Vf{s}'] - df['Vf1'])):
            V = np.maximum(V, 1e-12)
            pred = np.sqrt(np.mean(V))
            z = d / np.sqrt(V)
            ci = boot(lambda ix: np.std(d.values[ix]) / np.sqrt(np.mean(V.values[ix])), g)
            P(f's={s} [{vname:6s}] SD {d.std():.3f} (robust {rsd(d):.3f}) pred {pred:.3f} ratio {d.std()/pred:.2f} '
              f'[{ci[0]:.2f},{ci[1]:.2f}] robust ratio {rsd(d)/pred:.2f}; P(|z|<1.96) {np.mean(np.abs(z) < 1.96):.2f}; '
              f'mean z {z.mean():+.2f}; SD z {z.std():.2f}')
    for s in (4, 2):
        d = np.log(df[f's2e{s}']) - np.log(df['s2e1'])
        V = (df[f'Ve{s}'] - df['Ve1']) / np.exp(2 * np.log(df['s2e1']))
        z = d / np.sqrt(np.maximum(V, 1e-12))
        P(f'  log s2e s={s}: SD {d.std():.3f} pred {np.sqrt(V.mean()):.3f} ratio {d.std()/np.sqrt(V.mean()):.2f}; '
          f'P(|z|<1.96) {np.mean(np.abs(z) < 1.96):.2f}; mean z {z.mean():+.2f}')
    # rate: c (n_s^-r - n_1^-r) fitted to the two contrast variances
    def fit_r(ix):
        v4 = np.var((df['T4'] - df['T1']).values[ix]); v2 = np.var((df['T2'] - df['T1']).values[ix])
        n4, n2, n1 = df.n4.values[ix].mean(), df.n2.values[ix].mean(), df.n1.values[ix].mean()
        rs = np.linspace(0.01, 3, 600)
        ratio = (n4 ** -rs - n1 ** -rs) / (n2 ** -rs - n1 ** -rs)
        return rs[np.argmin(np.abs(ratio - v4 / v2))]
    ix = np.arange(len(df))
    r = fit_r(ix); ci = boot(fit_r, g)
    rv = np.log(df.V4.mean() / df.V1.mean()) / np.log(df.n1.mean() / df.n4.mean())
    rv2 = np.log(df.V2.mean() / df.V1.mean()) / np.log(df.n1.mean() / df.n2.mean())
    P(f'  rate: empirical exponent r of Var(T_s-T_1) = c(n_s^-r - n_1^-r): {r:.2f} [{ci[0]:.2f},{ci[1]:.2f}]; '
      f'model-based local exponent of V_s: {rv:.2f} (n/4..n), {rv2:.2f} (n/2..n); Theorem 4: {2*2/(4*(NU+1)):.2f}; no noise: 1')


def qv(df, tag):
    P(f'--- {tag}: ML vs quadrature (QV) estimator, contrasts with T_1 (ML, full density)')
    g = df.date.values
    for k, name in (('a', 'q_a (proved band)'), ('f', 'q_full_ex (station band, exact regressors)')):
        for s in (4, 2, 1):
            d = df[f'q{k}{s}'] - df['T1']
            Vq = df[f'q{k}sd{s}'] ** 2
            pred = np.sqrt(np.maximum(Vq - df['V1'], 0).mean())
            bias_pred = (df[f'q{k}E{s}'] - df['T1']).mean()
            eff = lambda ix: df.V1.values[ix].mean() / (df.V1.values[ix].mean() + np.var(d.values[ix]))
            ci = boot(eff, g)
            P(f'{name} s={s} #K={int(df[f"q{k}nk{s}"].median())}: SD(q-T1) {d.std():.3f} pred {pred:.3f}; mean(q-T1) {d.mean():+.3f} '
              f'(pred bias {bias_pred:+.3f}); implied efficiency vs ML at n_1 {eff(np.arange(len(df))):.4f} [{ci[0]:.4f},{ci[1]:.4f}]; '
              f'SD(T{s}-T1) {np.std(df[f"T{s}"]-df["T1"]) if s>1 else 0:.3f}')


def nuis(df, tag):
    P(f'--- {tag}: sigma^2 and alpha across densities')
    for s in (4, 2, 1):
        P(f's={s} n~{df[f"n{s}"].mean():.0f}: SD over days log alpha {df[f"la{s}"].std():.2f}, log sigma^2 {df[f"ls2{s}"].std():.2f}, '
          f'log phi {df[f"T{s}"].std():.2f}; corr(log s2, log alpha) {np.corrcoef(df[f"ls2{s}"], df[f"la{s}"])[0,1]:+.2f}; '
          f'alpha at bound {df[f"ab{s}"].mean():.2f}; s2e at bound {df[f"gb{s}"].mean():.2f}; median range {np.exp(-df[f"la{s}"]).median():.0f} km; '
          f'finite-sample SE log alpha (median) {np.sqrt(df[f"Vla{s}"]).median():.2f}')
    for s in (4, 2):
        d = df[f'la{s}'] - df['la1']
        P(f'  contrast log alpha s={s}: SD {d.std():.2f} (robust {rsd(d):.2f}), median |d| / SE_full(log alpha, n_s) '
          f'{np.median(np.abs(d)/np.sqrt(df[f"Vla{s}"])):.2f}')


def regime(df, tag):
    P(f'--- {tag}: regime')
    for s in (4, 2, 1):
        P(f's={s}: n {df[f"n{s}"].mean():.0f}, theory SE log phi median {np.sqrt(df[f"V{s}"]).median():.3f} (finite-sample '
          f'{np.sqrt(df[f"Vf{s}"]).median():.3f}; (2/n)^1/2 = {np.sqrt(2/df[f"n{s}"].mean()):.3f}); N_n {df[f"Nn{s}"].median():.4f} '
          f'rad/km vs sampling pi(n/|D|)^1/2 {df[f"Ns{s}"].median():.4f}; ratio {np.median(df[f"Nn{s}"]/df[f"Ns{s}"]):.2f}; '
          f'median s2e {df[f"s2e{s}"].median():.3f}')


real = table(R['real'], 'real')
sim = table(S['sim'], 'sim')
P(f'nu fixed = {NU}; alpha_b = {R["alpha_b"]:.5f} /km (range {1/R["alpha_b"]:.0f} km); days {len(real)}; simulated replicates {len(sim)}')
regime(real, 'REAL')
calib(real, 'REAL')
calib(sim, 'SIM (Gaussian, fitted model, same designs)')
P('  sim: SD over reps of T1 - truth {:.3f} vs theory SE {:.3f}; mean T1 - truth {:+.3f}'.format(
    (sim.T1 - sim.truth).std(), np.sqrt(sim.V1).mean(), (sim.T1 - sim.truth).mean()))
qv(real, 'REAL')
qv(sim, 'SIM')
nuis(real, 'REAL')
nuis(sim, 'SIM')
P('--- diagnostics (real)')
P(f'innovation excess kurtosis: median {real['kurt'].median():.2f}, IQR {real['kurt'].quantile(.25):.2f}-{real['kurt'].quantile(.75):.2f}; '
  f'sim median {sim['kurt'].median():.2f}')
hz = np.array([(r['halves']['W'][0] - r['halves']['E'][0]) / np.sqrt(r['halves']['W'][1] + r['halves']['E'][1]) for r in R['real']])
P(f'halves test W-E: SD of z {hz.std():.2f}, mean z {hz.mean():+.2f}, fraction |z|>3 {np.mean(np.abs(hz) > 3):.2f}')
nf = pd.read_csv(os.path.join(OUT, 'pilot_nu.csv'))
for s in (4, 2):
    v = np.array([r['nufree'][s]['nu'] for r in R['real']])
    P(f'nu-hat (nu free) s={s}: median {np.median(v):.2f} IQR {np.percentile(v,25):.2f}-{np.percentile(v,75):.2f}; at bound {np.mean([r["nufree"][s]["nubound"] for r in R["real"]]):.2f}')
P(f'nu-hat (nu free) s=1: median {nf.nu.median():.2f} IQR {nf.nu.quantile(.25):.2f}-{nf.nu.quantile(.75):.2f}; at bound {nf.nubound.mean():.2f}')
d = np.array([r['nufree'][2]['nu'] for r in R['real']]) - nf.set_index('date').loc[[r['date'] for r in R['real']], 'nu'].values
P(f'  contrast nu_2 - nu_1: mean {d.mean():+.2f}, median {np.median(d):+.2f}, SD {d.std():.2f}')
real.to_csv(os.path.join(OUT, f'pilot_real_nu{NU}.csv'), index=False)
sim.to_csv(os.path.join(OUT, f'pilot_sim_nu{NU}.csv'), index=False)
open(os.path.join(OUT, f'pilot_nu{NU}.log'), 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
