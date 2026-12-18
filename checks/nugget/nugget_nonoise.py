"""Reference values without noise for Section F-sec:numerics:nugget: the boundary entry I_11 - J_11 on the grid (d = 1, D = [0,1]) at mu1 = 0,
mu0 = 1, g = 1/2, with no measurement error (s2 = 0), using the exact and folded-Whittle routines of nugget_info.py.
Output: out/nugget_nonoise.txt."""
import numpy as np
from nugget_info import exact, whittle
print("gamma = 0.5, no noise, mu1 = 0: boundary entry, exact I_11, Whittle J_11, difference")
for n in (250, 1000, 4000):
    E = exact(n, 0.5, 0.0); W = whittle(n, 0.5, 0.0)
    print(f"n={n:5d}  I11 {E[1,1]:7.4f}  J11 {W[1,1]:7.4f}  I11-J11 {E[1,1]-W[1,1]:6.4f}", flush=True)
