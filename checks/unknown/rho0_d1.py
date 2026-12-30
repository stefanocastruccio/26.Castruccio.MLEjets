# Closed-form limit rho0 = int Lam0 / sqrt(2 pi int Lam0^2) on [-pi,pi), d=1, beta0=1 (Theorem 3 constant for the d=1 check).
import numpy as np
x,wq=np.polynomial.legendre.leggauss(20000); w=(x+1)/2*np.pi; wq=wq*np.pi/2
q=np.arange(-20000,20001)[:,None]; num=np.zeros_like(w); den=np.zeros_like(w)
for ch in np.array_split(np.arange(len(w)),200):
    u=np.abs(w[ch][None,:]+2*np.pi*q); num[ch]=(-2*np.log(u)*u**-2.).sum(0); den[ch]=(u**-2.).sum(0)
Lam=num/den; I1=2*np.sum(wq*Lam); I2=2*np.sum(wq*Lam**2)
print('rho0 =', I1/np.sqrt(2*np.pi*I2))
