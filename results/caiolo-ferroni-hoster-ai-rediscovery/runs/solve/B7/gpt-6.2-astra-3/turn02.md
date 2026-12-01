```python
from pathlib import Path
src = '''
from math import comb, prod
from functools import lru_cache
from itertools import product
import numpy as np
import sympy as sp

@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n: return 1
    if k<0 or k>n: return 0
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# Component (n, q, d): PG of vector dimension n, truncated to rank d;
# q=1 means the Boolean lattice on n atoms before truncation.
def th(types,R):
    zero=tuple(0 for _ in types)
    pts=sorted((p for p in product(*(range(d+1) for n,q,d in types)) if sum(p)<R),key=sum)
    def sub(v,u):
        return prod(gb(n if j==d else j,i,q) if i<j else 1
                    for i,j,(n,q,d) in zip(v,u,types))
    def sup(v,u):
        return prod(gb(n-i,j-i,q) if j<d else 1 for i,j,(n,q,d) in zip(v,u,types))
    h={}; mob={}
    def compute(u,lo,mu,count):
        r=sum(u) if u else R
        a=[mu[zero]]+[0]*max(0,r-1)
        for v in lo:
            j=r-sum(v)
            w=count(v)*mu[v]
            for k,b in enumerate(h[v]):
                for i in range(1,j): a[k+i]+=w*b
        return a
    for u in pts:
        lo=[v for v in h if all(i<=j for i,j in zip(v,u))]
        mu={u:1}
        for v in reversed(lo):
            s=sum(sup(v,w)*(-1)**(sum(w)-sum(v))*mu[w] for w in mu if w!=u and all(i<=j for i,j in zip(v,w)))
            # number of intermediate w between fixed v and u: componentwise quotient
            def mid(w):
                return prod(gb((n if k==d else k)-i,j-i,q) if j<k else 1 for i,j,k,(n,q,d) in zip(v,w,u,types))
            s=sum(mid(w)*(-1)**(sum(u)-sum(w))*mu[w] for w in mu if all(i<=j for i,j in zip(v,w)))
            mu[v]=-(-1)**(sum(u)-sum(v))*s
        h[u]=compute(u,lo,mu,lambda v:sub(v,u)) if lo else [1]
    mu={}
    for v in reversed(pts):
        # use sum over upper flats, including the top with coefficient 1
        mu[v]=-(-1)**(R-sum(v))*(1+sum(sup(v,w)*(-1)**(R-sum(w))*m for w,m in mu.items() if all(i<=j for i,j in zip(v,w))))
    return compute(None,pts,mu,lambda v:sup(zero,v))

def gamma(h):
    d=len(h)-1
    g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
'''
p=Path("dual_search.py");p.write_text(src)
exec(src)
for c,r in [(((4,1,4),),3),(((5,2,5),),5),(((5,10,5),(2,1,2)),5)]:
    a=th(c,r);print(c,r,a,gamma(a))
```

