```python
from functools import lru_cache as memo
from itertools import combinations
from math import comb, log, exp
import random, numpy as np
rng=random.Random(9217)
@memo(None)
def g(d): return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def add(a,b,c,m):
    for i,x in enumerate(b):
        for j,y in enumerate(c): a[i+j]+=x*y*m
def measure(h):
    if len(h)<3: return 1.
    # Use negative-axis brackets from a Sturm test if floating point suggests failure.
    s=(log(h[0])-log(h[-1]))/(len(h)-1)
    co=[exp(log(x)-log(h[0])+i*s) for i,x in enumerate(h)]
    a=np.roots(co[::-1])
    if any(abs(x.imag)>abs(x)*1e-6 for x in a):
        import sympy as sp
        t=sp.symbols('t'); p=sp.Poly.from_list(h[::-1],t).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree(): return -1
        return 1.
    a=sorted(-x.real for x in a)
    return min((y-x)/y for x,y in zip(a,a[1:]))
# Thick Dowling on a complete multipartite graph. Nonzero blocks in a flat
# are singletons or meet >=2 parts. Contracting a mixed block gives a universal vertex.
@memo(None)
def contractions(parts):
    nb=len(parts); n=sum(parts); totals={}
    from itertools import product
    for cnt in product(*(range(v+1) for v in parts)):
        # choose the subsets of singleton vertices
        m=1
        for v,c in zip(parts,cnt): m*=comb(v,c)
        rest=tuple(v-c for v,c in zip(parts,cnt))
        for (u,pw),num in mixed(rest).items():
            low=tuple(sorted([c for c in cnt if c]+[1]*u))
            key=low,pw
            totals[key]=totals.get(key,0)+m*num
    return totals
@memo(None)
def mixed(rest):
    from itertools import product
    if not any(rest):return {(0,0):1}
    i=next(i for i,v in enumerate(rest) if v)
    v=list(rest);v[i]-=1
    out=mixed(tuple(v)).copy() # distinguished vertex goes to zero block
    for sub in product(*(range(a+1) for a in v)):
        if not any(c for j,c in enumerate(sub) if j!=i):continue
        ways=1
        for a,b in zip(v,sub):ways*=comb(a,b)
        sz=sum(sub)
        for (u,pw),num in mixed(tuple(a-b for a,b in zip(v,sub))).items():
            key=(u+1,pw+sz);out[key]=out.get(key,0)+ways*num
    return out
@memo(None)
def H(parts,q,r):
    n=sum(parts); out=[(-1)**(r+1)*v for v in g(r-1)]
    for (low,pw),m in contractions(parts).items():
        j=n-sum(low)
        if 0<j<r:add(out,H(low,q,r-j),g(j),(-1)**(j+1)*m*q**pw)
    return out
best=(1,None); count=0
for n in range(5,16):
    cases={(n//2,n-n//2),(2,n-2),(1,n-1),(n//3,n//3,n-2*(n//3))}
    for parts in cases:
        for q in (1,2,3,17,257,10**9):
            for r in {5,n,n-1}:
                h=H(tuple(sorted(parts)),q,r);w=measure(h);count+=1
                if w<best[0]: best=w,(parts,r,q)
                if w<0: print('candidate',best,h);quit()
    print(n,best,flush=True)
    mixed.cache_clear();contractions.cache_clear();H.cache_clear()
print(count)
```
