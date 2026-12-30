"""Measurement error and a non-uniform design (d = 1, D = [0,1]): points t_k = F^{-1}((k-1/2)/n) for the density rho(x) = 0.25 + 1.5 x.
Exact information with a nugget s2 = 0.1 against two predictions: the uniform-density Whittle formula (noise level s2/(2 pi n)) and the
local-density formula J = (1/(4 pi)) int_0^1 int_R d_a g d_b g / g_x^2 dw dx, g_x = f + s2/(2 pi n rho(x)). Model and coordinates as in
nugget_designs.py."""
import numpy as np, sys
from scipy.integrate import quad
sys.path.insert(0, '.'); from nugget_designs import exact, summ
a0, a1 = 0.25, 1.5
def Finv(u): return (-a0+np.sqrt(a0*a0+2*a1*u))/a1
def rho(x): return a0+a1*x
def whittle_local(n, g, s2, local=True):
    f = lambda w: 1/(1+w*w); b = lambda w: (1+w*w)**(-1-g/2)
    xs, wx = np.polynomial.legendre.leggauss(16); xs = (xs+1)/2; wx = wx/2
    I = np.zeros((3, 3))
    for x, wq in zip(xs, wx):
        r = rho(x) if local else 1.0; c = s2/(2*np.pi*n*r)
        d = [f, b, lambda w: 1/(2*np.pi*n*r)]
        for i in range(3):
            for j in range(i, 3):
                v = 2*quad(lambda w: d[i](w)*d[j](w)/(f(w)+c)**2, 0, np.pi*n, limit=500, points=[1, 10, 100])[0]/(4*np.pi)
                I[i, j] += wq*v
    I = np.triu(I)+np.triu(I, 1).T
    return I
s2 = 0.1
for g in (0.25, 0.5):
    print(f"gamma={g}: (tau, mu1, mu1_eff, s2)")
    for n in (500, 1000, 2000):
        T = Finv((np.arange(n)+0.5)/n)[:, None]
        E = exact(T, g, s2); Wl = whittle_local(n, g, s2); Wu = whittle_local(n, g, s2, local=False)
        fmt = lambda I: "%.2f/%.3f/%.3f/%.0f" % (*summ(I), I[2, 2])
        print(f" n={n}: exact {fmt(E)}  local {fmt(Wl)}  uniform {fmt(Wu)}", flush=True)
