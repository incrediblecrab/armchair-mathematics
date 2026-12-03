```python
# A permutation-equivariant unit-vector lift of the Chebyshev cubic.
# Optimize its mixing weight with symmetric parity kernels subject to *all*
# three-point sign inequalities. Triples are enumerated by their 8 cell counts.
import numpy as np
from math import comb
from scipy.optimize import linprog
from itertools import product

def weakcomp(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in weakcomp(n-i,k-1):
                yield (i,)+rest

def experiment(n):
    kraw=np.array([[sum((-1)**j*comb(h,j)*comb(n-h,k-j)
                        for j in range(k+1) if j<=h and k-j<=n-h)/comb(n,k)
                     for k in range(4)] for h in range(n+1)])
    # v(x) = T3(t)u + U2(t)(D_x u - t u), u=(1,...,1)/sqrt(n).
    # Invariant inner product uses only two layer biases and overlap.
    t=np.arange(n+1)*(-2/n)+1
    T=4*t**3-3*t
    U=4*t**2-1
    gram=T[:,None,None]*T[None,:,None]+U[:,None,None]*U[None,:,None]*(
        t[None,None,:]-t[:,None,None]*t[None,:,None])
    bits=np.array(list(product([0,1],repeat=3)))
    features=np.stack([*bits.T, bits[:,0]^bits[:,1], bits[:,0]^bits[:,2],
                       bits[:,1]^bits[:,2]])
    signs=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
    # Keep one strongest constraint per signed histogram of pair distances.
    seen={}
    def insert(C):
        a,b,c,i,j,k=features@C.T
        vals=np.stack([gram[a,b,i],gram[a,c,j],gram[b,c,k]])
        for s in signs:
            g=s@vals
            relevant=np.flatnonzero(g < -1-1e-10)
            for r in relevant:
                key=tuple(sorted((int(s[z]),int(h[r])) for z,h in enumerate((i,j,k))))
                seen[key]=min(seen.get(key,0),g[r])
    from itertools import islice
    it=weakcomp(n,8)
    while chunk:=list(islice(it,8000)):
        insert(np.array(chunk))
    A=[[-v,*(-sum(s*kraw[h] for s,h in key))] for key,v in seen.items()]
    L=(3-12/n+8/n**2)**2
    obj=[L,0,1,0,0]
    lp=linprog(-np.array(obj),A_ub=A or None,b_ub=np.ones(len(A)) if A else None,
               A_eq=[np.ones(5)],b_eq=[1],bounds=(0,None),method="highs")
    print("n",n,"raw",round(L,6),"triangle-feasible objective",round(-lp.fun,7),
          "weights [lift,parities 0..3]",lp.x.round(6),"cuts",len(A),flush=True)

for n in (6,9,12,16,20):
    experiment(n)
```
