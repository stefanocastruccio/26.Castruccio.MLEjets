"""Thresholds a_iid, a_strat of Proposition prop:quad for Matern in d=4 (beta = nu + 2), their inverses,
and the cutoff in nu below which a_strat is given by its second term. Writes out/matern_d4_thresholds.txt."""
import math, os

def thresholds(nu, d=4):
    beta = nu + d / 2
    s = min(2 * beta - d, 2.0)
    a_iid = d / (2 * beta + d / 2)
    a_strat = min((d + 2) / (2 * beta + 2 + d / 2), (d + s) / (2 * beta + d / 2))
    return a_iid, a_strat

cut = (math.sqrt(13) - 3) / 2  # root of nu^2 + 3 nu - 1: 3/(nu+4) = (2+nu)/(3+nu)
lines = ["cutoff (sqrt(13)-3)/2 = %.6f" % cut, "nu  a_iid  1/a_iid  a_strat  1/a_strat  (nu+3)/2  (nu+4)/3"]
for nu in [0.1, 0.2, 0.3, cut, 0.31, 0.5, 1.0, 1.5, 2.0, 2.5]:
    ai, as_ = thresholds(nu)
    lines.append("%.4f  %.4f  %.4f  %.4f  %.4f  %.4f  %.4f" % (nu, ai, 1 / ai, as_, 1 / as_, (nu + 3) / 2, (nu + 4) / 3))
os.makedirs(os.path.join(os.path.dirname(__file__), "out"), exist_ok=True)
txt = "\n".join(lines) + "\n"
open(os.path.join(os.path.dirname(__file__), "out", "matern_d4_thresholds.txt"), "w").write(txt)
print(txt)
