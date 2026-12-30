"""Table for the Supplementary Material (paper/tables/jointmle_d2.tex) from out/jointmle_d2_m*.txt. Run from this folder."""
import numpy as np, glob, re
from common import Cnu
tau0 = np.log(Cnu(0.5, 2)); rows = []
for fn in sorted(glob.glob('out/jointmle_d2_m*.txt'), key=lambda f: int(re.findall(r'm(\d+)', f)[0])):
    m = int(re.findall(r'm(\d+)', fn)[0]); A = np.loadtxt(fn, ndmin=2); n = m*m
    q1, q2, q3 = np.percentile(A[:, 1], [25, 50, 75])
    rows.append((m, len(A), np.sqrt(2/n), A[:, 0].std(ddof=1), A[:, 0].mean()-tau0, A[:, 2].std(ddof=1), A[:, 2].mean()-tau0, q1, q2, q3,
                 np.corrcoef(A[:, 0], np.log(A[:, 1]))[0, 1]))
with open('../../paper/tables/jointmle_d2.tex', 'w') as fh:
    fh.write("\\begin{tabular}{rr|c|cc|cc|ccc|c}\n\\toprule\n & & & \\multicolumn{2}{c|}{joint} & \\multicolumn{2}{c|}{$\\alpha$ fixed at 6} & \\multicolumn{3}{c|}{$\\hat\\alpha$ (joint)} & \\\\\n")
    fh.write("$m$ & reps & bound & sd & bias & sd & bias & $q_{25}$ & median & $q_{75}$ & corr\\\\\\midrule\n")
    for r in rows:
        fh.write(f"{r[0]} & {r[1]} & {r[2]:.4f} & {r[3]:.4f} & {r[4]:+.4f} & {r[5]:.4f} & {r[6]:+.4f} & {r[7]:.2f} & {r[8]:.2f} & {r[9]:.2f} & {r[10]:.2f}\\\\\n")
    fh.write("\\bottomrule\n\\end{tabular}\n")
for r in rows: print(' '.join(f'{x:.4g}' for x in r))
