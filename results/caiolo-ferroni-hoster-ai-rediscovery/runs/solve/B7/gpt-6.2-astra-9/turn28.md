```python
from math import factorial, floor
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
import numpy as np
@lru_cache(None)
def terms(r):
    W={}
    for k in range((r+1)//2):
        for S in combinations(range(1,r-1),k):
            if any(j==i+1 for i,j in zip(S,S[1:])):continue
            for z in range(1<<k):
                t=tuple(s for j,s in enumerate(S) if z>>j&1)
                if t not in W:W[t]=[0]*((r+1)//2)
                W[t][k]+=(-1)**(k-len(t))
    return [(tuple(zip((0,)+t,t+(r,))),[(i,c) for i,c in enumerate(w) if c]) for t,w in W.items()]
def gam(a):
    r=len(a);acc=[0]
    for v in a:acc.append(acc[-1]+v)
    B=[[1]*(r+1) for i in a]
    for i in range(r):
        for j in range(i+1,r+1):B[i][j]=B[i][j-1]*(acc[j]-acc[i])
    g=[0]*((r+1)//2);N=factorial(sum(a))
    for blocks,w in terms(r):
        den=1
        for i,j in blocks:den*=B[i][j]
        assert N%den==0
        v=N//den
        for k,m in w:g[k]+=m*v
    return g
def comps(n,r):
    for c in combinations(range(1,n),r-1):
        yield tuple(b-a for a,b in zip((0,)+c,c+(n,)))
def scan(n,r):
    G=[gam((1,)+k) for k in comps(n-1,r-1)]
    d=(r-1)//2
    roots=[]
    for g in G:
        assert len(g)==d+1 and min(g)>0
        w=np.roots([c/g[0] for c in g[::-1]])
        if np.max(abs(w.imag))>1e-8:return None
        roots.append(sorted(w.real))
    w=np.array(roots);pts=[]
    for a,b in zip(w.max(axis=0)[:-1],w.min(axis=0)[1:]):
        if not a<b:return None
        for den in range(1,50000):
            num=floor(a*den)+1
            if num<b*den:break
        else:return None
        pts.append(Fraction(num,den))
    for j,p in enumerate(pts):
        vals=[p.numerator**k*p.denominator**(d-k)*(-1)**(d-j-1) for k in range(d+1)]
        assert all(sum(x*y for x,y in zip(g,vals))>0 for g in G)
    return pts
for n in [15,16,17]:
    cert={};fails=[]
    for r in range(5,n+1):
        p=scan(n,r)
        if p is None:fails.append(r)
        else:cert[r]=[str(z) for z in p]
    print(n,"ranks with no certificate",fails,"separators",cert,flush=True)
```

