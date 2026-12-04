```python
import numpy as np
from itertools import product
from math import comb, sqrt
from scipy.optimize import linprog

# Project an arbitrary gate, not necessarily symmetric, by averaging within
# its two derivative-sign classes. Variables are the unbiased Fourier LEVEL
# SUMS (0/1 output) on the two classes. No Boolean realization is assumed.
def binrow(n,p):
    return np.array([comb(n,i)*p**i*(1-p)**(n-i) for i in range(n+1)])
def kraw(n,t,k):
    return sum((-1)**i*comb(t,i)*comb(n-t,k-i)
               for i in range(k+1) if i<=t and k-i<=n-t)/comb(n,k)
def setup(m):
    n=12-m
    idx=[(a,b) for a,b in product(range(m+1),range(n+1)) if a+b<=5]
    # v[i,j] is the output probability on the layer pair (i,j).
    v=np.array([[[kraw(m,i,a)*kraw(n,j,b) for a,b in idx]
                 for j in range(n+1)] for i in range(m+1)])
    A=list(v.reshape(-1,len(idx)))+list(-v.reshape(-1,len(idx)))
    rhs=[1.]*(len(A)//2)+[0.]*(len(A)//2)
    for u,w in product(range(m+1),range(n+1)):
        if u+w<6: continue
        x,y=binrow(u,.5),binrow(w,.5)
        prob=x[:,None]*y
        for i,j in product(range(m-u+1),range(n-w+1)):
            vv=v[i:i+u+1,j:j+w+1]
            mean=np.einsum('ij,ijk->k',prob,vv)
            dx=np.einsum('ij,i,ijk->k',prob,4*np.arange(u+1)-2*u,vv)
            dy=np.einsum('ij,j,ijk->k',prob,4*np.arange(w+1)-2*w,vv)
            # Apply the logged sharp quintic bound, then average the
            # restrictions having these fixed and free counts.
            for e in (-1,1):
                for s in (-1,1):
                    for t in (-1,1):
                        A.append(2*e*mean+s*dx+t*dy); rhs.append(17/8+e)
    return idx,v,np.array(A),np.array(rhs)

for m in range(7):
    n=12-m
    idx,v,A,B=setup(m)
    print("class sizes",m,n,"inequalities",len(B),flush=True)
    stats=[]
    for p in (1/64,1/32,1/16,1/8,3/16,1/4,5/16,3/8,7/16,1/2):
        X,Y=binrow(m,p),binrow(n,p)
        prob=X[:,None]*Y
        mean=np.einsum('ij,ijk->k',prob,v)
        signed=np.einsum('ij,ij,ijk->k',prob,
                 (np.arange(m+1)[:,None]-np.arange(n+1)[None,:]-(m-n)*p)/(p*(1-p)),v)
        best=-1
        for s in (-1,1):
            res=linprog(-s*signed,A_ub=A,b_ub=B,A_eq=[mean],b_eq=[p],
                        bounds=(None,None),method='highs')
            if res.success: best=max(best,-res.fun)
        stats.append(round(best,5))
    print("absolute signed-slope upper bounds at sampled fixed biases:",stats,flush=True)
```
