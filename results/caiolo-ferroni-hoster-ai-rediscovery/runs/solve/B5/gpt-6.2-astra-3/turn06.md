```python
# Try frame matroids of gain graphs: each vertex has a half-edge,
# and each edge has a copy for every gain in a cyclic group of order q.
# Unlike a full Dowling geometry, an arbitrary underlying graph lets
# dense and sparse neighborhoods occur in the same connected matroid.
import itertools, math, random, time
from functools import lru_cache as cache
import networkx as nx
import sympy as sp
import numpy as np
from math import comb

def graph(G):
    return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
def bits(a):
    while a:
        b=a&-a; yield b.bit_length()-1; a-=b
@cache(None)
def induce(G,s):
    vs=list(bits(s))
    return tuple(sum(1<<j for j,u in enumerate(vs) if (G[v]>>u)&1) for v in vs)
@cache(None)
def connected(G,s):
    t=s&-s
    while True:
        a=t
        for v in bits(t): a|=G[v]&s
        if a==t:return t==s
        t=a
@cache(None)
def parts(G,s):
    if not s:return ((),)
    a=s&-s; t=s; out=[]
    while t:
        if t&a and connected(G,t):
            out.extend((t,)+B for B in parts(G,s^t))
        t=(t-1)&s
    return tuple(out)
def mul(p,q):
    h=[0]*(len(p)+len(q)-1)
    for i,c in enumerate(p):
        for j,d in enumerate(q):h[i+j]+=c*d
    return tuple(h)
@cache(None)
def chrom(G):
    # Coefficients in ordinary powers via partitions into independent sets.
    n=len(G)
    if not n:return (1,)
    def rec(s,k):
        if not s:
            counts[k]+=1;return
        a=s&-s;t=s
        while t:
            if t&a and not any(G[v]&t for v in bits(t)):rec(s^t,k+1)
            t=(t-1)&s
    counts=[0]*(n+1);rec((1<<n)-1,0)
    fall=(1,); h=[0]*(n+1)
    for k,c in enumerate(counts):
        for j,w in enumerate(fall):h[j]+=w*c
        fall=mul(fall,(-k,1))
    return tuple(h)

@cache(None)
def structure(G):
    n=len(G); allv=(1<<n)-1; out={}
    for z in range(allv+1):
        for bs in parts(G,allv^z):
            d=n-len(bs)
            if not d:continue
            neigh=[0]*len(bs)
            for i,b in enumerate(bs):
                for v in bits(b):neigh[i]|=G[v]
            up=tuple(sum(1<<j for j,c in enumerate(bs) if j!=i and N&c) for i,N in enumerate(neigh))
            lo=(1,)
            for b in bs:
                if b&(b-1):lo=mul(lo,chrom(induce(G,b))[1:][::-1])
            key=(d,up,lo,chrom(induce(G,z)),d-z.bit_count())
            out[key]=out.get(key,0)+1
    return tuple(out.items())

@cache(None)
def framechar(p,q):
    n=len(p)-1; h=[0]*(n+1)
    for i,c in enumerate(p):
        for j in range(i+1):
            h[n-j]+=c*q**(n-i)*comb(i,j)*(-1)**(i-j)
    return tuple(h)
@cache(None)
def H(G,q):
    n=len(G)
    if n<=1:return (1,)
    h=[0]*n
    for (d,up,lo,p,k),m in structure(G):
        chi=mul(lo,framechar(p,q))
        assert len(chi)==d+1 and sum(chi)==0
        # Ascending coefficients of reversed chi / (x-1).
        red=[]; run=0
        for c in chi[:-1]:
            run-=c;red.append(run)
        w=m*q**k*(-1)**d
        for j,c in enumerate(mul(red,H(up,q))):h[j]+=w*c
    assert h==h[::-1]
    return tuple(h)

def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g
x=sp.Symbol("x")
assert H(graph(nx.complete_graph(3)),1)==(6,18,6)
assert H(graph(nx.empty_graph(5)),9)==(1,26,66,26,1)
start=time.monotonic(); rng=random.Random(93841)
graphs=[g for g in nx.graph_atlas_g() if 5<=len(g)<=7 and nx.is_connected(g)]
rng.shuffle(graphs)
best={}; checked=0; exhausted=True
for i,G in enumerate(graphs):
    for q in (1,2,7,128,100003):
        h=H(graph(G),q);g=gamma(h); r=len(G); checked+=1
        if len(g)==3:
            delta=g[1]**2-4*g[0]*g[2];s=delta/g[1]**2
            bad=delta<0
        else:
            a,b,c,d=g
            delta=18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d
            s=delta/(b*b*c*c);bad=delta<0
        if bad:
            print("COUNTEREXAMPLE frame",sorted(G.edges()),q,h,g,"discriminant",delta);raise SystemExit
        if r not in best or s<best[r][0]:best[r]=(s,sorted(G.edges()),q,g)
    if time.monotonic()-start>175:
        exhausted=False;break
print("exact quadratic/cubic gamma discriminant checks:",checked,"of",len(graphs)*5)
for r in sorted(best):print(r,best[r])
```

