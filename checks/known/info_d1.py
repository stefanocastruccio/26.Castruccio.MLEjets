# Exact Fisher information of grid data vs folded Whittle information, d=1.
# f = mu0 (1+w^2)^{-1} + mu1 (1+w^2)^{-p1},  p1 = 1 + g/2  (relative order g of b1)
import numpy as np, sys
from scipy.special import kv, gamma
from scipy.linalg import cho_factor, cho_solve
def cov(x,p):  # int e^{iwx}(1+w^2)^{-p} dw
    x=np.abs(x); out=np.empty_like(x); z=x==0
    out[z]=np.sqrt(np.pi)*gamma(p-0.5)/gamma(p)
    xx=x[~z]; out[~z]=2*np.sqrt(np.pi)/gamma(p)*(xx/2)**(p-0.5)*kv(p-0.5,xx)
    return out
g=float(sys.argv[1]) if len(sys.argv)>1 else 0.25
p1=1+g/2; mu0,mu1=1.0,1.0
def whittle(h,P=4000):
    w=np.linspace(-np.pi/h,np.pi/h,200001)[:-1]+np.pi/h/200000
    f=np.zeros_like(w); b0=np.zeros_like(w); b1=np.zeros_like(w)
    for q in range(-P,P+1):
        u=w+2*np.pi*q/h; B0=(1+u*u)**-1; B1=(1+u*u)**-p1
        b0+=B0; b1+=B1
    f=mu0*b0+mu1*b1
    dw=w[1]-w[0]; I=np.zeros((2,2)); bs=[b0/f,b1/f]
    for i in range(2):
        for j in range(2): I[i,j]=0.5/(2*np.pi)*np.sum(bs[i]*bs[j])*dw
    return I
print("g=",g)
for n in [250,500,1000,2000,4000]:
    h=1.0/n; t=np.arange(n)*h; X=np.abs(t[:,None]-t[None,:])
    S0=cov(X,1.0); S1=cov(X,p1); S=mu0*S0+mu1*S1
    c=cho_factor(S); A=[cho_solve(c,S0),cho_solve(c,S1)]
    I=np.array([[0.5*np.trace(A[i]@A[j]) for j in range(2)] for i in range(2)])
    W=whittle(h)
    print(n, "exact", np.round(I.ravel(),3), "whittle", np.round(W.ravel(),3), "ratio", np.round((I/W).ravel(),4))
