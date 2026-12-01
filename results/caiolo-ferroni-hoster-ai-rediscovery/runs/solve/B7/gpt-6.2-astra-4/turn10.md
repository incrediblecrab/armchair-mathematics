```python
from math import comb
from functools import lru_cache
import numpy as np, sympy as sp, time
cache=lru_cache(None)
@cache
def G(n,k,q):
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def fh(r,n,q,s,k):
    # Rank-k truncation of PG(r-1,q) direct sum U(s,n).
    if not k:return (1,),(1,)
    p=[0]*k;f=[0]*(k+1)
    for j in range(k):
        row=[0]*(j+1)
        for h in range(max(0,j-s),min(r,j)+1):
            t=j-h;m=G(r,h,q)*(1 if t==s else comb(n,t))
            for i,c in enumerate(fh(h,n if t==s else t,q,t,j)[0]):row[i]+=m*c
        gap=k-j;sg=(-1)**(gap-1); acc=0
        for i in range(k+1):
            if i<=j:acc+=sg*row[i]
            if i>gap:acc-=sg*row[i-gap-1]
            f[i]+=acc
            if i<k:p[i]+=acc-(sg*row[i-gap] if i>=gap else 0)
    return tuple(f),tuple(p)
def gam(p):
    d=len(p)-1;g=[]
    for j in range(d//2+1):g.append(p[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def search():
    ntest=0;best=(1,None);start=time.time()
    for q in [32,2,1024,3,7]:
        for r in range(5,16):
            for cut in range(max(5,r-3),r+3):
                for s in range(max(1,cut-r),cut+1):
                    for n in sorted(set([s,s+1,2*s]+[max(s,int(q**e*c)) for e in [0.5,1,1.5,2,2.5,3,4,5,7,10] for c in [.1,.5,1,2,10]])):
                        z=(r,n,q,s,cut)
                        h=fh(*z)[1];g=gam(h);ntest+=1
                        roots=np.roots([c/g[0] for c in g[::-1]])
                        if any(abs(x.imag/x.real)>1e-6 for x in roots):
                            p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
                            if any(b.count_roots(-sp.oo,0)<b.degree() for b,e in p.sqf_list()[1]):
                                print("FOUND",z,h,g);return
                        a=sorted(abs(x) for x in roots); sep=min((v-u)/(v+u) for u,v in zip(a,a[1:]))
                        if sep<best[0]:best=sep,z
                    if time.time()-start>175:print("partial",ntest,best);return
            fh.cache_clear()
    print("checked",ntest,best)
search()
```
