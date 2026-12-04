```python
from math import comb, ceil
from fractions import Fraction as Q
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def K(n,i,r):
    return sum((-1)**v*C(r,v)*C(n-r,i-v) for v in range(i+1))

@lru_cache(None)
def matching(n,i,r):
    # Choose one coordinate from each pair and fix the unpaired bits.
    p=min(i,n-i)
    out=[0,0]
    for v in range(p+1):
        left=r-2*v
        h=C(p,v)*C(n-2*p,left)
        out[(v+(left if i>p else 0))%2]+=h
    return tuple(Q(x,C(n,r)) for x in out)

for m in (6,8,10,12):
    n,d=24-m,(m//2)%2
    R=[(r,s,u) for r in range(m+1) for s in range(n+1) for u in range(2)
       if (r+s+d*u)%2==0 and (r,s,u)!=(0,0,0)]
    P=[(i,j,z) for i in range(m+1) for j in range(n+1) for z in range(2)
       if (0,0,0)!=(i,j,z)<=(m-i,n-j,z^d)]
    E=[]; be=[]; I=[]; bi=[]
    for i,j,z in P:
        row=[Q(K(m,i,r)*K(n,j,s)*(-1)**(z*u),C(m,i)*C(n,j))
             for r,s,u in R]
        forbidden=((i,j,z)==(0,0,1) or
                   (i+j in (4,12,20) and i%2==0 and z==(i//2)%2))
        if forbidden: E.append(row); be.append(-1)
        else: I.append(row); bi.append(-1)
    I0=len(I)
    for w in (4,12):
        for i in range(0,m+1,2):
            j=w-i
            if not 0<=j<=n: continue
            row=[]
            for r,s,u in R:
                x,y=matching(m,i,r),matching(n,j,s)
                h=(1+u*(i//2))%2
                row.append(x[0]*y[h]+x[1]*y[1^h])
            # If no vertex of this matching cube hits the binary target,
            # its affine image is separated from that target by a character.
            I.append(row); bi.append(1)
    # Both u-cosets have equal size; identity is omitted from u=0.
    E.append([Q((-1)**u) for r,s,u in R]); be.append(-1)
    caps=[min(256,C(m,r)*C(n,s)) for r,s,u in R]
    res=linprog(np.ones(len(R)),A_eq=np.array(E,float),b_eq=be,
                A_ub=-np.array(I,float),b_ub=-np.array(bi),
                bounds=list(zip(np.zeros(len(R)),caps)),method="highs-ds")
    if not res.success:
        print(m,res.message,flush=True)
        continue
    L=10**11
    ey=[Q(round(float(x)*L),L) for x in res.eqlin.marginals]
    iy=[max(Q(0),Q(round(-float(x)*L),L)) for x in res.ineqlin.marginals]
    lb=1+sum(a*b for a,b in zip(ey,be))+sum(a*b for a,b in zip(iy,bi))
    nz=[(a,row) for a,row in zip(ey+iy,E+I) if a]
    lb+=sum(c*min(0,1-sum(a*row[k] for a,row in nz)) for k,c in enumerate(caps))
    print(m,"matching inequalities",len(I)-I0,"active",sum(bool(v) for v in iy[I0:]),
          "LP",1+res.fun,"certified dual size >=",ceil(lb),"required 512",flush=True)
```
