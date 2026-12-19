```python
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import isqrt, lcm
import networkx as nx

# All rooted BFS layerings of width <= 2, with no bound on order or rank.
# Optimize the long odd arm gap. Rank 5 is a saturated state meaning >= 5.
W, K = 2, 5
Pmax = (3*W-1)**2
M = lcm(*range(1,Pmax+1))
def factor(p):
    h = max(i for i in range(1,isqrt(p)+1) if p%(i*i)==0)
    return p//(h*h), p//h
basis = sorted({factor(p)[0] for p in range(1,Pmax+1)})
def cost(P, halves):
    v = [0]*len(basis)
    v[0] = halves*(M//2)
    for p in P:
        s,b = factor(p)
        v[basis.index(s)] += M//b
    return tuple(v)
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
@lru_cache(None)
def scales(bits):
    return tuple(isqrt(s << (2*bits)) for s in basis)
def less(a,b):
    if a == b:
        return False
    d = tuple(x-y for x,y in zip(a,b))
    err = sum(map(abs,d))
    bits = 64
    while True:
        z = sum(x*y for x,y in zip(d,scales(bits)))
        if abs(z)>err:
            return z<0
        bits *= 2

# Each frontier vertex stores (final corrected degree, number of pending
# edges to next layer). Score edges exactly when their second layer arrives.
@lru_cache(None)
def transitions(S):
    out = {}
    if not any(q for d,q in S):
        return out
    for t in range(1,W+1):
        for rows in product(*(combinations(range(t),q) for d,q in S)):
            cross = tuple((i,j) for i,row in enumerate(rows) for j in row)
            inc = Counter(j for i,j in cross)
            if len(inc)!=t:
                continue
            possible = tuple(combinations(range(t),2))
            for mask in range(1<<len(possible)):
                inside = tuple(edge for k,edge in enumerate(possible) if mask>>k&1)
                pre = [inc[j]+sum(j in edge for edge in inside) for j in range(t)]
                h = len(cross)+len(inside)-t
                for qs in product(range(W+1),repeat=t):
                    T = tuple((p+q,q) for p,q in zip(pre,qs))
                    order = sorted(range(t), key=T.__getitem__)
                    ix = {j:i for i,j in enumerate(order)}
                    key = (tuple(T[j] for j in order),h)
                    val = cost([S[i][0]*T[j][0] for i,j in cross]
                               +[T[i][0]*T[j][0] for i,j in inside], -1)
                    if key not in out or less(val,out[key][0]):
                        out[key] = (val,(t,tuple((i,ix[j]) for i,j in cross),
                                        tuple((ix[i],ix[j]) for i,j in inside)))
    return out

dist, trace, todo, queued = {}, {}, deque(), set()
def relax(key,val,path):
    if key not in dist or less(val,dist[key]):
        assert len(path)<2000, "inspect for a negative cycle"
        dist[key],trace[key] = val,path
        if key not in queued:
            todo.append(key)
            queued.add(key)

for q in range(1,W+1):
    relax((((1+q,q),),0),cost([2,2*(1+q)],-3),())
while todo:
    key = todo.popleft()
    queued.remove(key)
    S,c = key
    for (T,h),(v,step) in transitions(S).items():
        relax((T,min(K,c+h)),add(dist[key],v),trace[key]+(step,))

print("reachable frontier/rank states",len(dist))
for rank in range(K+1):
    win = None
    for key,v in dist.items():
        S,c = key
        if c==rank and not any(q for d,q in S):
            if win is None or less(v,dist[win]):
                win = key
    B = nx.Graph()
    B.add_node(0)
    prev = [0]
    for t,cross,inside in trace[win]:
        new = list(range(len(B),len(B)+t))
        B.add_edges_from((prev[i],new[j]) for i,j in cross)
        B.add_edges_from((new[i],new[j]) for i,j in inside)
        prev = new
    e = nx.eccentricity(B,0)
    assert e==len(trace[win])
    L = e+1
    G = B.copy()
    nx.add_path(G,[0]+list(range(len(B),len(B)+L)))
    r = nx.radius(G)
    H = Counter(G.degree(i)*G.degree(j) for i,j in G.edges())
    assert cost(H.elements(),-2*r)==dist[win]
    print("rank",rank if rank<K else ">=5",
          "exact minimum {s: coeff of sqrt(s)}",
          {s:str(Fraction(v,M)) for s,v in zip(basis,dist[win]) if v},
          "root 0, cap edges",sorted(B.edges()),"L",L,"r",r,"products",dict(H))
```
