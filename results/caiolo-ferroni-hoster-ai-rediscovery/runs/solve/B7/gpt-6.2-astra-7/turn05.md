```python
# Search frame matroids of group-expanded graphs, including every joint.
# Rank is the vertex count. A flat consists of a zero block plus connected,
# gain-labeled blocks on the remaining vertices; contracting it gives a
# smaller graph of the same kind.
import itertools, math, collections, functools, time
import networkx as nx, numpy as np
from math import comb
from functools import lru_cache

@lru_cache(None)
def parts(n):
    if n==0:return ((),)
    h=1<<(n-1)
    return tuple(p+(h,) for p in parts(n-1))+tuple(p[:i]+(p[i]|h,)+p[i+1:] for p in parts(n-1) for i in range(len(p)))

def canonkey(G):
    return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))

@lru_cache(None)
def minors(a):
    n=len(a)
    nb=[0]*(1<<n);conn=[True]*(1<<n)
    for s in range(1,1<<n):
        lo=s&-s;nb[s]=nb[s-lo]|a[lo.bit_length()-1]
        reach=lo
        while (v:=reach|nb[reach]&s)!=reach:reach=v
        conn[s]=reach==s
    out=collections.Counter()
    for p in parts(n+1):
        # vertex n marks the zero block
        b=tuple(c for c in p if c<1<<n)
        k=len(b)
        if k==0 or k==n or not all(conn[c] for c in b):continue
        g=tuple(sum(1<<j for j,d in enumerate(b) if i!=j and nb[c]&d) for i,c in enumerate(b))
        out[g,sum(c.bit_count()-1 for c in b)]+=1
    return tuple((g,e,c) for (g,e),c in out.items())

@lru_cache(None)
def D(k):
    return tuple((-1)**i*comb(k-i,i) for i in range(k//2+1))

@lru_cache(None)
def gam(a,q):
    r=len(a);h=[(-1)**(r-1)*v for v in D(r-1)]
    for g,e,m in minors(a):
        k=r-len(g); v=(-1)**(k-1)*m*q**e
        for i,b in enumerate(gam(g,q)):
            for j,c in enumerate(D(k)):h[i+j]+=v*b*c
    return tuple(h)

def disc(g):
    if len(g)<3:return 1
    if len(g)==3:
        a,b,c=g;return b*b-4*a*c
    if len(g)==4:
        d,c,b,a=g;return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    raise ValueError
t=time.monotonic();cnt=0;best=(1,None)
for G in nx.graph_atlas_g():
    if len(G)<5:continue
    a=canonkey(G)
    for q in (1,2,4,10,100,10**5):
        g=gam(a,q);cnt+=1
        if disc(g)<0:print("COUNTEREXAMPLE",a,q,g,disc(g));raise SystemExit
        z=sorted(np.roots([c/max(g) for c in g[::-1]]))
        s=min(abs((v-w)/(v+w)) for v,w in zip(z,z[1:]))
        if s<best[0]:best=s,(a,q,g)
print("exact quadratic/cubic discriminants checked",cnt,"closest",best,"seconds",round(time.monotonic()-t,1))
```


