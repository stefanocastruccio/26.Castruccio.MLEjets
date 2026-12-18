"""Exact Fisher information of grid data on [0,1]^2 versus the folded Whittle information.
f = mu0 (1+|w|^2)^{-p0} + mu1 (1+|w|^2)^{-p1}, p1 = p0 + g/2 (relative order g of the second term).
Folded densities are computed from the covariance by an FFT on a large torus (exponential decay)."""
import numpy as np, sys
from scipy.special import kv, gamma
from scipy.linalg import cho_factor, cho_solve
d=2
def cov(r,p):  # int_{R^2} e^{iw.x}(1+|w|^2)^{-p} dw
    r=np.asarray(r,float); out=np.empty_like(r); z=r==0
    out[z]=np.pi**(d/2)*gamma(p-d/2)/gamma(p)
    rr=r[~z]; out[~z]=(2*np.pi)**(d/2)*2**(1-p)/gamma(p)*rr**(p-d/2)*kv(p-d/2,rr)
    return out
p0=float(sys.argv[1]); g=float(sys.argv[2]); p1=p0+g/2
def whittle(h,T=48.0):
    M=int(round(T/h)); idx=np.fft.fftfreq(M)*M*h   # lags on torus of side T, spacing h
    X,Yy=np.meshgrid(idx,idx,indexing='ij'); R=np.hypot(X,Yy)
    fh=[]
    for p in (p0,p1):
        Kt=cov(R,p); F=np.real(np.fft.fft2(Kt))*(h/(2*np.pi))**d   # f_h at w = 2 pi m / T
        fh.append(F)
    f=fh[0]+fh[1]; s=[fh[0]/f, fh[1]/f]; dw=(2*np.pi/T)**d
    return np.array([[0.5/(2*np.pi)**d*np.sum(s[i]*s[j])*dw for j in range(2)] for i in range(2)])
print("p0=",p0,"g=",g)
for m in [16,24,32,48,64]:
    h=1.0/m; t=np.arange(m)*h; P=np.array([(a,b) for a in t for b in t])
    D=np.hypot(P[:,None,0]-P[None,:,0],P[:,None,1]-P[None,:,1])
    S0=cov(D,p0); S1=cov(D,p1); S=S0+S1
    c=cho_factor(S); A=[cho_solve(c,S0),cho_solve(c,S1)]
    I=np.array([[0.5*np.sum(A[i]*A[j].T) for j in range(2)] for i in range(2)])
    W=whittle(h)
    print(m*m, "exact", np.round(I.ravel(),3), "whittle", np.round(W.ravel(),3), "ratio", np.round((I/W).ravel(),4), flush=True)
