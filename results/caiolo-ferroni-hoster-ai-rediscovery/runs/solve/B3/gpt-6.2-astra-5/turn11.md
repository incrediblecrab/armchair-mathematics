```python
from functools import lru_cache as memo
from itertools import combinations
from math import comb
import networkx as nx
import sympy as sp

# Gain-graph matroid: coordinate points and e_i-g e_j on the graph edges,
# with g ranging over a multiplicative group of order q.
@memo(None)
def flats(n,E):
    adj=[0]*n
    for i,j in E:
        adj[i]|=1<<j; adj[j]|=1<<i
    def connected(B):
        S=B&-B; front=S
        while front:
            u=front&-front;front-=u
            v=adj[u.bit_length()-1]&B&~S
            S|=v; front|=v
        return S==B
    @memo(None)
    def parts(B):
        if not B:return [()]
        b=B&-B; A=B; out=[]
        while A:
            if A&b and connected(A):
                out.extend((A,)+p for p in parts(B^A))
            A=(A-1)&B
        return out
    def neighbors(B):
        a=0
        while B:
            u=B&-B;B-=u;a|=adj[u.bit_length()-1]
        return a
    from collections import Counter
    counts=Counter()
    for B in range(1,1<<n):
        for P in parts(B):
            k=len(P)
            if k==n:continue
            F=tuple((i,j) for i in range(k) for j in range(i+1,k) if neighbors(P[i])&P[j])
            counts[(k,F,B.bit_count()-k)]+=1
    return counts
@memo(None)
def C(j):
    return [(-1)**i*comb(j-i,i) for i in range(j//2+1)]
@memo(None)
def G(n,E,r,q):
    a=[(-1)**(r+1)*z for z in C(r-1)]
    for (k,F,s),v in flats(n,E).items():
        j=n-k
        if j>=r:continue
        f=(-1)**(j+1)*v*q**s
        for i,b in enumerate(G(k,F,r-j,q)):
            for h,c in enumerate(C(j)):a[h+i]+=f*b*c
    return tuple(a)
def real(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    u=sp.Poly.from_list(list(g[::-1]),sp.Symbol('u')).sqf_part()
    return u.count_roots(-sp.oo,0)==u.degree()
graphs=[g for g in nx.graph_atlas_g() if len(g)>=5]
total=0
for n in (5,6,7):
    cur=[g for g in graphs if len(g)==n]
    for g in cur:
        E=tuple(sorted((min(a,b),max(a,b)) for a,b in g.edges()))
        for r in range(5,n+1):
            for q in (1,2,4,16,256):
                h=G(n,E,r,q)
                if not real(h):
                    print("FOUND",n,E,r,q,h,flush=True)
                    raise SystemExit
                total+=1
    print(n,len(cur),total,flush=True)
```


