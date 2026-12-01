```python
from math import comb
from functools import lru_cache as C
import numpy as np
@C(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def counts(n,j,q):
    return ga(n,j,q) if q else comb(n,j)
def test(a,b,q,p,maxr):
    # For each possible top rank, all lower flats are products of subspaces.
    @C(None)
    def f(i,j):
        if i+j==0:return (1,)
        return fh(i,j,i+j)[0]
    def fh(i,j,r):
        hist=[[0]*(k+1) for k in range(r)]
        for s in range(min(r-1,i)+1):
            for t in range(min(r-1-s,j)+1):
                m=counts(i,s,q)*counts(j,t,p)
                for k,v in enumerate(f(s,t)):
                    hist[s+t][k]+=m*v
        A=[0]*(r+1);B=A[:]
        for k,row in enumerate(hist):
            d=r-k;sg=(-1)**(d+1)
            for u,v in enumerate(row):
                w=sg*v
                A[u+d+1:r+1]=A[u+d+1:r+1] # no-op
                A[u]+=w
                if u+d+1<=r:A[u+d+1]-=w
                B[u+d]-=w
        for u in range(r):A[u+1]+=A[u]
        return tuple(A),[v+w for v,w in zip(A,B)][:-1]
    out=[]
    for r in range(5,min(maxr,a+b)+1):
        h=fh(a,b,r)[1];g=[]
        for i in range((r-1)//2+1):
            z=h[i];g.append(z)
            for j in range(1,r-2*i):h[i+j]-=z*comb(r-1-2*i,j)
        if min(g)<=0:raise ValueError((a,b,q,p,r,g))
        # scale variable based on constant/leading coefficient
        import math
        logs=np.array([math.log(v) for v in g])
        logs-=np.arange(len(g))*((logs[-1]-logs[0])/(len(g)-1))
        roots=np.roots(np.exp(logs[::-1]-max(logs)))
        if any(z.imag for z in roots):
            import sympy as sp
            x=sp.Symbol('x')
            G=sp.Poly.from_list(g[::-1],x)
            n=G.sqf_part().count_roots(-sp.oo,0)
            if n<G.sqf_part().degree():
                print('HIT',a,b,q,p,r,g,flush=True);return False
        rs=sorted(abs(z) for z in roots)
        out.append((min(1-u/v for u,v in zip(rs,rs[1:])),r))
    print((a,b,q,p),min(out),flush=True);return True
for a,b,q,p in [(12,12,2,2),(16,16,2,3),(20,12,7,3),(25,18,101,2),(22,18,19,17),(25,4,101,101),(18,12,101,101),(25,5,1009,1),(24,7,7,1),(20,10,101,1),(19,17,1,1),(25,12,2,1)]:
    if not test(a,b,q,p,31):break
```
