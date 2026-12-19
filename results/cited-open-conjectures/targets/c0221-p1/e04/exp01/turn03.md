```python
from itertools import combinations
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

p = 1009

@lru_cache(None)
def comp(n,d):
    if n==1:
        return [(d,)]
    return [(v,)+a for v in range(d+1) for a in comp(n-1,d-v)]

@lru_cache(None)
def masks(n,s):
    return list(combinations(range(n),s)) if 0<=s<=n else []

def row_terms(n,k,e,a,J,t):
    for j in range(n if not e else n-1):
        if e and j in J:
            continue
        b = a[:j]+(a[j]+k,)+a[j+1:]
        I = tuple(sorted((*J,j))) if e else J
        sg = -1 if e and sum(i<j for i in J)%2 else 1
        yield (b,I), sg*(t[j]+a[j])

def sparse_rank(rows):
    piv={}
    for v in rows:
        v={j:x%p for j,x in v.items() if x%p}
        while v:
            c=min(v)
            if c not in piv:
                u=pow(v[c],-1,p)
                piv[c]={j:x*u%p for j,x in v.items()}
                break
            u=v[c]
            for j,x in piv[c].items():
                a=(v.get(j,0)-u*x)%p
                if a:
                    v[j]=a
                else:
                    v.pop(j,None)
    return len(piv)

def ce_test(n,B,h,t):
    # Exterior basis: first n-1 coordinate vectors and omega = sum of all n.
    # Work in wedge^h on just the first n-1; the omega copy is handled by pure rows.
    gs=[(k,e) for k in range(1,B+1) for e in (0,1) if e<=h]
    cols={(b,I):i for i,(b,I) in enumerate(
        (b,I) for b in comp(n,B) for I in masks(n-1,h))}
    names=[(g,a,J) for g in gs for a in comp(n,B-g[0])
           for J in masks(n-1,h-g[1])]
    idx={v:i for i,v in enumerate(names)}
    def classical():
        for (k,e),a,J in names:
            yield {cols[x]:(1 if c>0 else -1) for x,c in row_terms(n,k,e,a,J,t)}
    rank0=sparse_rank(classical())
    if rank0==len(cols):
        return len(cols),len(names),rank0,0,"full"
    def syzygies():
        for i,(k,e) in enumerate(gs):
            for l,f in gs[i:]:
                if k+l>B or e+f>h or ((k,e)==(l,f) and not e):
                    continue
                for a in comp(n,B-k-l):
                    for J in masks(n-1,h-e-f):
                        v={}
                        for x,c in row_terms(n,k,e,a,J,t):
                            key=idx[((l,f),*x)]
                            v[key]=v.get(key,0)+c
                        sign=1 if e*f else -1
                        for x,c in row_terms(n,l,f,a,J,t):
                            key=idx[((k,e),*x)]
                            v[key]=v.get(key,0)+sign*c
                        if k!=l and not e*f:
                            key=idx[((k+l,e+f),a,J)]
                            v[key]=v.get(key,0)-(k-l)
                        yield v
    rs=sparse_rank(syzygies())
    assert len(names)-rs>=rank0
    return len(cols),len(names),rank0,len(names)-rs-rank0,"CE"
start=monotonic()
for n,top,t in [(4,6,(448,459,926,651)),(5,6,(64,216,257,524,70))]:
    for B in range(1,top+1):
        for h in (1,2,3):
            print("n,B,h",n,B,h,"(cols,rows,rank0_mod,gap,type)",
                  ce_test(n,B,h,t),"sec",round(monotonic()-start,1),flush=True)
```
