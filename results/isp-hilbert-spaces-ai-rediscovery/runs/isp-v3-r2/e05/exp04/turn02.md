```python
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from scipy.sparse import coo_matrix, eye
from scipy.sparse.linalg import spsolve

@lru_cache(None)
def bit(j,i):
    m=1<<j
    if not (i&m):
        return {i:F(1),i+m:F(1)}
    d={i-m:F(-1),i:F(-1)}
    for t,b in bit(j+1,i-m).items():
        d[t]=d.get(t,0)+b/F(4**m)
    return d

def certificate(ds,t):
    # For every later fresh bit l>=h and every degree <=L-1,
    # p(T)e_(2^l) is a disjoint translated copy of p(T)e_0.
    # Thus t is the ENTIRE remaining squared coefficient budget.
    h=len(ds)
    L=1<<(h-1)
    cols=[]
    rows=[]; js=[]; vs=[]
    for i in range(L):
        col={i:1-sum(ds)}
        for j,d in enumerate(ds):
            for r,b in bit(j,i).items():
                col[r]=col.get(r,0)+d*b
        cols.append(col)
        for r,v in col.items():
            rows.append(r); js.append(i); vs.append(float(v))
    A=coo_matrix((vs,(rows,js)),shape=(2*L,L)).tocsc()
    v=spsolve(A.T@A+float(t)*eye(L),A.toarray()[0])
    u=[F(round(float(z)*2**36),2**36) for z in v]
    res=[F(-1)]+[F(0)]*(2*L-1)
    for col,z in zip(cols,u):
        for r,b in col.items():
            res[r]+=b*z
    U=sum(z*z for z in res)+t*sum(z*z for z in u)
    grad=[sum(b*res[r] for r,b in col.items())+t*z for col,z in zip(cols,u)]
    D=U-sum(z*z for z in grad)/t
    assert D<=U
    return (D*10**7).__floor__(),(U*10**7).__ceil__()

for name,coeff,total in [
    ('sum-one geometric',lambda j:F(1,2**(j+1)),F(1,3)),
    ('dyadic-block harmonic',lambda j:F(1,2**((j+1).bit_length()-1)),F(2))]:
    print(name,'brackets in units of 10^-7')
    for h in [4,6,8,9]:
        ds=[coeff(j) for j in range(h)]
        t=total-sum(d*d for d in ds)
        print('degree',2**(h-1)-1,'tail budget',t,'gap^2',certificate(ds,t))
```
