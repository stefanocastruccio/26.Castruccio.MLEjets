# Folded Whittle matrix in centered coordinates, d=1, with log-spaced quadrature (valid for very small h).
import numpy as np
beta0, theta0, g = 1.0, 1.0, 0.5
def whittle(h, P=3000):
    L=np.log(1/h)
    # unfolded part matters only near |w|~pi/h; fold with aliases computed explicitly
    x,wq=np.polynomial.legendre.leggauss(3000)
    s=(x+1)/2*(np.log(np.pi/h)-np.log(1e-3))+np.log(1e-3); w=np.exp(s); wq=wq*(np.log(np.pi/h)-np.log(1e-3))/2*w
    w=np.concatenate([np.linspace(0,1e-3,50)[:-1]+1e-3/98, w]); wq=np.concatenate([np.full(49,1e-3/49), wq])
    q=np.arange(-P,P+1)[:,None]; F=np.zeros_like(w); B1=np.zeros_like(w); Bb=np.zeros_like(w)
    for ch in np.array_split(np.arange(len(w)),30):
        u=w[ch][None,:]+2*np.pi*q/h; l=np.log1p(u*u); b0=(1+u*u)**-beta0; b1=(1+u*u)**(-beta0-g/2); f=b0+theta0*b1
        F[ch]=f.sum(0); B1[ch]=b1.sum(0); Bb[ch]=((2*L-l)*f).sum(0)
    s_=[np.ones_like(w),B1/F,Bb/F]
    return np.array([[2*np.sum(wq*s_[i]*s_[j])/(4*np.pi) for j in range(3)] for i in range(3)])
for e in (3,4,6,8,12):
    J=whittle(10.0**-e); D=np.diag(1/np.sqrt(np.diag(J))); G=D@J@D
    print(f"n=1e{e}: (tc,th)={G[0,1]:.3f} (tc,b)={G[0,2]:.3f} (th,b)={G[1,2]:.3f}  J_thth={J[1,1]:.3f}  J_thb/J_bb^(1/2)={J[1,2]/np.sqrt(J[2,2]):.3f}  slope check log(n)/(2pi)={e*np.log(10)/(2*np.pi):.3f}",flush=True)
