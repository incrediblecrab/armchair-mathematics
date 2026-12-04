```python
from math import comb
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def km(n):
    return np.array([[sum((-1)**h*comb(r,h)*comb(n-r,k-h)
                          for h in range(max(0,k+r-n),min(k,r)+1))
                      for r in range(n+1)] for k in range(n+1)],dtype=np.int64)

def test(m,r,s):
    # Replace b by b+c for any tag check c. Block labels in C4 are
    # respectively 3,1,2,0; the tag kernel alone has dual size 256.
    ns=(r,m-r,s,24-m-s)
    weights=list(product(*(range(n+1) for n in ns)))
    D=np.array([v for v in weights if sum(v)%2==0 and any(v)],dtype=int).T
    P=[v for v in weights if sum(v) in (4,12,20)
       and (3*v[0]+v[1]+2*v[2])%4==0
       and v<=tuple(n-x for n,x in zip(ns,v))]
    if not P: return 1
    V=np.array(P,dtype=int).T
    H=np.ones((len(P),D.shape[1]),dtype=np.int64)
    cap=np.ones(D.shape[1],dtype=np.int64)
    den=np.ones(len(P),dtype=np.int64)
    for n,v,w in zip(ns,V,D):
        H*=km(n)[v[:,None],w]
        cs=np.array([comb(n,i) for i in range(n+1)])
        cap*=cs[w]
        den*=cs[v]
    cap=np.minimum(cap,255)
    res=linprog(np.ones(len(cap)),A_eq=H/den[:,None],b_eq=-np.ones(len(P)),
                bounds=list(zip(np.zeros(len(cap)),cap)),method="highs-ds")
    if not res.success: return res.message
    # Exact weak-duality bound using integer multipliers on unnormalized
    # equations H B = -den, with a common denominator.
    scale=10**14
    y=[round(scale*float(v)/int(q)) for v,q in zip(res.eqlin.marginals,den)]
    nz=[i for i,v in enumerate(y) if v]
    lb=scale-sum(y[i]*int(den[i]) for i in nz)
    for j,c in enumerate(cap):
        slack=scale-sum(y[i]*int(H[i,j]) for i in nz)
        lb+=int(c)*min(0,slack)
    return -(-lb//scale)

for m in (6,8,10,12):
    vals={}
    for r in range(m//2+1):
        for s in range((24-m)//2+1):
            if (r+s-m//2)%2==0:
                vals[r,s]=test(m,r,s)
    print("m =",m,"certified dual size lower bounds:",vals,flush=True)
    print("excluded normalized (r,s) for the u=1 coset:",
          [k for k,v in vals.items() if isinstance(v,int) and v>256],flush=True)
```
