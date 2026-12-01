```python
from math import comb
from fractions import Fraction as Q
import random,time
import numpy as np
from itertools import accumulate
# Probe perfect matroid design parameters (not assumed realizable).
# Normalize each row of flag numbers by the number of ordered bases.
# After diagonal similarity, D[i,j]=prod_{k=j}^{i-1}1/(a[i]-a[k]).
# For scale, use superdiagonal=1 via rescaling by successive increments.
def coeff(a,exact=False):
    n=len(a)
    D=[[0]*i+[1] for i in range(n)]
    B=[[0]*i+[1] for i in range(n)]
    for i in range(1,n):
        for j in range(i-1,-1,-1):
            rat=Q(a[j+1]-a[j],a[i]-a[j]) if exact else (a[j+1]-a[j])/(a[i]-a[j])
            D[i][j]=D[i][j+1]*rat
            B[i][j]=-sum(D[i][k]*B[k][j] for k in range(j,i))
    H=[]
    for i,b in enumerate(B):
        h=[(-1)**i*b[0]]+[0]*max(0,i-1)
        for j in range(i-1):
            w=(-1)**(i-j)*b[j]
            for t,v in enumerate(H[j]):
                for k in range(1,i-j):h[t+k]+=w*v
        H.append(h)
    a=H[-1].copy();d=len(a)-1;g=[]
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1):a[j+i]-=v*comb(d-2*i,j)
    return g
start=time.monotonic();random.seed(173)
for it in range(15000):
    r=random.randint(5,14)
    ds=[1]
    for j in range(1,r):
        ds.append(ds[-1]*random.choice([1,1,1,2,3,12,10000])+random.choice([0,0,1]))
    a=[0]+list(accumulate(ds));g=coeff(a)
    if min(g)<=0 or max(abs(np.roots(g[::-1]).imag),default=0)>1e-7:
        g=coeff(a,True)
        import sympy as sp
        p=sp.Poly.from_list(g[::-1],sp.Symbol('x'))
        if min(g)<0 or p.count_roots(-sp.oo,0)!=p.degree():
            print("Non-real or invalid PMD template:",ds,g);break
else:
    print("No violating PMD template")
```

