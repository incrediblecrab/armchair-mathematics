```python
from itertools import combinations
from functools import lru_cache
from math import isqrt
from fractions import Fraction
from collections import Counter
import networkx as nx

S = 10**8
def weights(a,b):
    q = 4*S*S*a*b
    z = isqrt(q)
    p = S*(a+b)
    return ((p-z-(z*z != q))//(a*b), (p-z+a*b-1)//(a*b))
W = {(a,b): weights(a,b)[1] for a in range(1,6) for b in range(1,6)}
assert all(10*d*W[d,2] <= S*(d-2) for d in (2,3,4))
assert all(4*(W[1,d]-weights(d,2)[0]) <= S for d in (2,3,4))
print("h=3, Delta<=4: F <= 29/10")

def partitions(k):
    def rec(i, blocks):
        if i == k:
            yield tuple(blocks)
            return
        for j in range(len(blocks)):
            yield from rec(i+1, blocks[:j]+[blocks[j]+(i,)]+blocks[j+1:])
        yield from rec(i+1, blocks+[(i,)])
    yield from rec(0, [])

def components(blocks):
    if not blocks:
        yield ()
        return
    a, rest = blocks[0], blocks[1:]
    for tail in components(rest):
        for length in (0,1,2):
            yield ((a,(),length),)+tail
    for j,b in enumerate(rest):
        for tail in components(rest[:j]+rest[j+1:]):
            for length in (1,2):
                yield ((a,b,length),)+tail

profiles = [[] for _ in range(6)]
for k in range(6):
    for blocks in partitions(k):
        for cc in components(blocks):
            ds = [0]*k
            internal = 0
            for a,b,length in cc:
                da,db = len(a)+(length>0),len(b)+1
                if max(da,db)>5:
                    break
                for i in a: ds[i] = da
                for i in b: ds[i] = db
                if length == 1: internal += W[da,db]
                if length == 2: internal += W[da,2]+W[2,db]
            else:
                profiles[k].append((tuple(ds),internal,cc))

@lru_cache(None)
def external(active_degrees):
    bins = Counter()
    best, example = -1, None
    for ds,t,cc in profiles[len(active_degrees)]:
        f = t+sum(W[a,b] for a,b in zip(active_degrees,ds))
        bins[f] += 1
        if f>best: best,example = f,cc
    return bins,best,example

tested = possible = 0
best, witness = -1,None
for H in nx.graph_atlas_g():
    if len(H)!=5: continue
    for k in range(6):
        for active in combinations(range(5),k):
            deg = [1+H.degree(i)+(i in active) for i in range(5)]
            if max(deg)>5: continue
            base = sum(W[5,d] for d in deg)+sum(W[deg[i],deg[j]] for i,j in H.edges())
            bins,top,cc = external(tuple(deg[i] for i in active))
            tested += sum(bins.values())
            possible += sum(count for t,count in bins.items() if t+base>3*S)
            if base+top>best:
                best = base+top
                witness = (list(H.edges()),active,cc)

edges,active,cc = witness
G = nx.Graph()
G.add_edges_from((5,i) for i in range(5))
G.add_edges_from(edges)
for a,b,length in cc:
    p = len(G)
    G.add_node(p)
    G.add_edges_from((active[i],p) for i in a)
    G.add_edges_from((p+j,p+j+1) for j in range(length))
    G.add_edges_from((active[i],p+length) for i in b)
hist = Counter(tuple(sorted((G.degree(i),G.degree(j)))) for i,j in G.edges())
assert sum(W[x]*m for x,m in hist.items())==best
print("h=3, Delta=5 profiles, survivors:",tested,possible)
print("Certified uniform upper bound for F:",best,"/",S)
print("Top-bound representative: degree pairs",sorted(hist.items()))
print("Edges",sorted(tuple(sorted(e)) for e in G.edges()),"radius",nx.radius(G))

# First screen for the alternative c=9 kernel search.
def ceilroot(q):
    z = isqrt(q)
    return z + (z*z!=q)
def coefficients(d):
    a = Fraction(2*S,2*S+ceilroot(2*d*S*S))
    b = Fraction(2*isqrt(d*S*S)-ceilroot(2*d*S*S),d*S)
    return a,b

for d in range(3,12):
    a,b = coefficients(d)
    survivors = []
    t = 0
    while True:
        U = (1-a-b)*t+8*(1-2*a)
        if U <= t-2: break
        for h in range(max(t,d)-2, -(-U.numerator//U.denominator)):
            survivors.append((t,h))
        t += 1
    print("c=9 Delta",d,"surviving (leaves,h)",survivors)
# For d>=11 the worst case t=d also fails: (d+16)alpha+d*beta
# equals sqrt(2)*x-2+36/(x+2), x=sqrt(2d), increasing for x>=sqrt(22).
a,b = coefficients(11)
assert 27*a+11*b>10
```
