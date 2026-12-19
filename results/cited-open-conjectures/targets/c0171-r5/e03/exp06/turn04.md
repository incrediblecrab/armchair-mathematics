```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt
import networkx as nx

# Minimize over arbitrary pendant forests on each cyclic 2-core H.
# Shortening an arm by two (3 -> 1 included) saves >=1 in R and
# lowers radius by <=1. Shortening two distinct arms of length >=2
# by one each does the same. If two arms have the same support and
# one is now a single leaf, delete it: its sibling arm dominates it
# from outside that arm, and a third neighbor dominates it from inside.
# A deepest branching vertex off H would have two such child arms.
# Hence only distinct supported leaves and at most one 2-edge arm remain.
Q = 1 << 72
@lru_cache(None)
def wt(p):
    return isqrt(Q*Q//p)

@lru_cache(None)
def term(p):
    h = max(i for i in range(1,isqrt(p)+1) if p%(i*i)==0)
    return p//(h*h), Fraction(h,p)

def coeff(P,r):
    b = Counter({1: Fraction(-r)})
    for p in P:
        s,f = term(p)
        b[s] += f
    return {s:f for s,f in sorted(b.items()) if f}

counts, best = Counter(), {}
def record(key, lo, P, r, w):
    counts[key] += 1
    if key in best:
        z,Ps,rs,_ = best[key]
        if lo >= z+len(Ps):
            return
        if lo+len(P) > z:
            assert coeff(P,r) == coeff(Ps,rs)
            return
    best[key] = (lo,P,r,w)

for H in nx.graph_atlas_g():
    n = len(H)
    if n < 3 or min(dict(H.degree()).values()) < 2 or not nx.is_connected(H):
        continue
    E = tuple(sorted(H.edges()))
    c = len(E)-n+1
    counts["cores"] += 1
    if c>=5:
        counts["rank>=5 cores"] += 1
    d = [H.degree(i) for i in range(n)]
    ds = [list(nx.single_source_shortest_path_length(H,i)[j] for j in range(n))
          for i in range(n)]
    for mask in range(1<<n):
        S = tuple(i for i in range(n) if mask>>i&1)
        D = [d[i]+((mask>>i)&1) for i in range(n)]
        coreP = tuple(D[i]*D[j] for i,j in E)
        leafP = tuple(D[i] for i in S)
        base = sum(map(wt,coreP))+sum(map(wt,leafP))
        ecc = [max(row[i]+((mask>>i)&1) for i in range(n)) for row in ds]
        # With lengths <=2 on a nontrivial core there is always a core center.
        for a in (-1,)+S:
            if a<0:
                P, r, z = coreP+leafP, min(ecc), base
                typ = "leaves only" if S else "bare"
            else:
                r = min(max(f,row[a]+2) for f,row in zip(ecc,ds))
                P = coreP+tuple(D[i] for i in S if i!=a)+(2*D[a],2)
                z = base-wt(D[a])+wt(2*D[a])+wt(2)
                typ = "one length-2 arm"
            lo = z-r*Q
            if lo<=0 and coeff(P,r):
                print("inspect",E,S,a,r,Counter(P),lo,flush=True)
                raise ArithmeticError
            w = (E,S,a)
            record("all "+typ,lo,P,r,w)
            if c>=5:
                record("rank>=5 "+typ,lo,P,r,w)

print("counts",dict(counts))
for key,(_,P,r,(E,S,a)) in best.items():
    G = nx.Graph(E)
    for i in S:
        v = len(G)
        G.add_edge(i,v)
        if i==a:
            G.add_edge(v,v+1)
    assert nx.radius(G)==r
    assert Counter(P)==Counter(G.degree(i)*G.degree(j) for i,j in G.edges())
    print(key,"min gap",coeff(P,r),"core edges",E,"supports",S,
          "length-2 support",a,"radius",r,"products",dict(sorted(Counter(P).items())))
```
