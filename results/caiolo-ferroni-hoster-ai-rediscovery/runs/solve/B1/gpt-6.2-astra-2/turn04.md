```python
from functools import lru_cache as memo
from itertools import combinations
from math import comb
import networkx as nx, numpy as np
from random import Random
C=memo(None)
def cut(G,B):
    return tuple(sum(1<<j for j,y in enumerate(B) if G[x]>>y&1) for x in B)
@C
def parts(n):
    if not n:return ((),)
    L=[]
    for p in parts(n-1):
        for i in range(len(p)):
            L.append(p[:i]+(p[i]+(n-1,),)+p[i+1:])
        L.append(p+((n-1,),))
    return L
@C
def chrom(G):
    n=len(G); a=[0]*(n+1)
    for p in parts(n):
        if any(any(G[i]>>j&1 for i,j in combinations(B,2)) for B in p):continue
        f=[1]
        for j in range(len(p)): f=mul(f,[-j,1])
        for j,v in enumerate(f):a[j]+=v
    return tuple(a)
def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return v
@C
def gainchar(G,q):
    n=len(G); v=[0]*(n+1)
    for i,c in enumerate(chrom(G)):
        for j in range(i+1):
            v[j]+=c*q**(n-i)*comb(i,j)*(-1)**(i-j)
    return tuple(v)
@C
def subtypes(G):
    n=len(G); L=[]
    for p in parts(n+1):
        Z=next(B[:-1] for B in p if n in B)
        P=tuple(B for B in p if n not in B)
        if len(P)==n:continue
        f=[1]
        for B in P:
            c=chrom(cut(G,B))
            if not c[1]: break
            f=mul(f,c[1:])
        else:
            Q=tuple(sum(1<<j for j,B in enumerate(P) if i!=j and any(G[x]>>y&1 for x in A for y in B)) for i,A in enumerate(P))
            L.append((cut(G,Z),tuple(f),n-len(Z)-len(P),Q))
    return L
@C
def hh(G,q):
    n=len(G)
    if not n:return (1,)
    H=[0]*n
    for Z,f,e,Q in subtypes(G):
        k=mul(gainchar(Z,q),f)
        # reversed chi(x) is ascending coefficient list in reverse order
        # divide by (x-1): ascending coeffs are negatives of prefix sums
        s=0; a=[]
        for v in k[:0:-1]:
            s-=v;a.append(s*(-1)**(n-len(Q)))
        b=mul(a,hh(Q,q))
        for i,v in enumerate(b): H[i]+=q**e*v
    return tuple(H)
def test(H):
    n=len(H)-1; g=[]
    for i in range(n//2+1):
        g.append(H[i]-sum(x*comb(n-2*j,i-j) for j,x in enumerate(g)))
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g[::-1];return 18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d<0
    return np.max(abs(np.roots(g[::-1]).imag))>1e-6
rng=Random(97)
for n in (5,6,7,8):
    S=[nx.path_graph(n),nx.star_graph(n-1),nx.cycle_graph(n),nx.complete_graph(n),*nx.nonisomorphic_trees(n)]
    S += [nx.gnp_random_graph(n,rng.random(),seed=rng) for _ in range(10)]
    for g in S:
        G=tuple(sum(1<<j for j in g[i]) for i in range(n))
        for q in (1,3,101,100000):
            H=hh(G,q)
            if test(H):print('HIT',G,q,H);raise SystemExit
        subtypes.cache_clear();hh.cache_clear()
    print('done',n,flush=True)
```
