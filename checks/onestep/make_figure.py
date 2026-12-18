"""Figure for Section 7 (paper/figures/onestep_d2.pdf) and the table for Appendix F (paper/tables/onestep_d2.tex), from out/onestep_d2_m*.txt.
Run from this folder: python3 make_figure.py [max_reps]. The bound is the exact inverse information at the truth (recomputed here)."""
import numpy as np, sys, os, glob, re
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from scipy.linalg import cho_factor, cho_solve
from scipy.spatial.distance import pdist, squareform
from common import Cnu, matern_cov
d, nu0, al = 2, 0.5, 4.0; beta0 = nu0 + d/2; tau0 = np.log(Cnu(nu0, d))
maxr = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
def G(D, beta, alpha):
    v = beta - d/2; return matern_cov(D, v, alpha, 1/(alpha**(2*v)*Cnu(v, d)))
def bound(m):
    n = m*m; Lh = np.log(m); g = (np.arange(m)+.5)/m; X = np.stack(np.meshgrid(g, g, indexing='ij'), -1).reshape(-1, 2); D = squareform(pdist(X))
    S0 = np.exp(tau0)*G(D, beta0, al); e = 1e-4; dS = np.exp(tau0)*(G(D, beta0+e, al) - G(D, beta0-e, al))/(2*e)
    A = cho_solve(cho_factor(S0 + 1e-10*np.eye(n)), dS + 2*Lh*S0)
    I = np.array([[n/2, .5*np.trace(A)], [.5*np.trace(A), .5*np.sum(A*A.T)]]); return np.sqrt(np.diag(np.linalg.inv(I)))
rows = []
for fn in sorted(glob.glob('out/onestep_d2_m*.txt'), key=lambda f: int(re.findall(r'm(\d+)', f)[0])):
    m = int(re.findall(r'm(\d+)', fn)[0]); A = np.loadtxt(fn, ndmin=2)[:maxr]
    if len(A) < 20: continue
    Lh = np.log(m); cen = lambda t, b: t - 2*(b - beta0)*Lh
    sd = {}
    for k, nm in enumerate(('closed', 'one', 'two', 'mle')):
        t, b = A[:, 2*k], A[:, 2*k+1]; sd[nm] = (cen(t, b).std(ddof=1), b.std(ddof=1), b.mean())
    fb = f'out/pilot_fallback_m{m}.txt'; nfb = sum(1 for l in open(fb) if int(l) < len(A)) if os.path.exists(fb) else 0
    rows.append((m, len(A), bound(m), sd, nfb, np.corrcoef(A[:, 3], A[:, 7])[0, 1], np.corrcoef(A[:, 5], A[:, 7])[0, 1]))
# figure (style of Castruccio 2026, Figure 1: simulation as connected markers, theory dashed)
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42,
                     "axes.titlesize": 8.5, "axes.titlelocation": "left"})
COL = {'closed': '#257de0', 'one': '#f47230', 'mle': '#00b894'}; MK = {'closed': 'o', 'one': 's', 'mle': '^'}
LAB = {'closed': 'closed form', 'one': 'one step', 'mle': 'maximum likelihood'}
frows = [r for r in rows if r[0] >= 24]   # as in Castruccio (2026), Figure 1(b): from m = 24 (m = 16 only in the table)
ms = [r[0] for r in frows]
fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.8))
for j, (a, title) in enumerate(((ax[0], r"(a) $d=2$: smoothness $\hat\beta$"), (ax[1], r"(b) $d=2$: centered leading coefficient $\hat\tau^{\mathrm{c}}$"))):
    jj = 1 if j == 0 else 0
    for nm in ('closed', 'one', 'mle'):
        y = [r[3][nm][jj] for r in frows]
        a.plot(ms, y, MK[nm] + '-', color=COL[nm], ms=6, mec='white', mew=1, lw=1.5)
    a.plot(ms, [r[2][jj] for r in frows], '--', color='0.35', lw=1.3)
    a.set_xticks(ms); a.set_ylim(bottom=0); a.set_xlim(ms[0]-3, ms[-1]+3)
    a.set_xlabel("grid size $m$ (points per axis)"); a.set_ylabel("standard deviation"); a.grid(axis='y', color='0.9', lw=0.6)
    a.set_title(title)
ax[1].legend(handles=[Line2D([], [], marker=MK[k], color=COL[k], lw=1.5, ms=5, label=LAB[k]) for k in ('closed', 'one', 'mle')] +
             [Line2D([], [], ls='--', color='0.35', lw=1.3, label='bound (exact information)')], frameon=False, fontsize=7.5, loc='upper right')
fig.tight_layout(); os.makedirs('../../paper/figures', exist_ok=True); fig.savefig('../../paper/figures/onestep_d2.pdf'); plt.close(fig)
# table
os.makedirs('../../paper/tables', exist_ok=True)
with open('../../paper/tables/onestep_d2.tex', 'w') as fh:
    fh.write("\\begin{tabular}{rrr|cccc|c|cccc|c}\n\\toprule\n & & & \\multicolumn{5}{c|}{sd of $\\hat\\beta$} & \\multicolumn{5}{c}{sd of $\\hat\\tau^{\\mathrm c}$}\\\\\n")
    fh.write("$m$ & reps & fb & closed & one & two & ML & bound & closed & one & two & ML & bound\\\\\\midrule\n")
    for m, n, b, sd, nfb, c1, c2 in rows:
        fh.write(f"{m} & {n} & {nfb} & " + " & ".join(f"{sd[k][1]:.4f}" for k in ('closed', 'one', 'two', 'mle')) + f" & {b[1]:.4f} & "
                 + " & ".join(f"{sd[k][0]:.4f}" for k in ('closed', 'one', 'two', 'mle')) + f" & {b[0]:.4f}\\\\\n")
    fh.write("\\bottomrule\n\\end{tabular}\n")
for m, n, b, sd, nfb, c1, c2 in rows:
    print(f"m={m} reps={n} fallback={nfb} bound(beta,tau^c)=({b[1]:.4f},{b[0]:.4f}) " + " ".join(f"{k}:({sd[k][1]:.4f},{sd[k][0]:.4f},mean_b={sd[k][2]:.4f})" for k in sd)
          + f" corr(one,mle)={c1:.3f} corr(two,mle)={c2:.3f}")
