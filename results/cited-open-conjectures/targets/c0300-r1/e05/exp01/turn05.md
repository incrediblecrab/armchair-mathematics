```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Cover every bipartite patch H, regardless of its order. Keep the five
# ports distinct and identify all NONPORT vertices within each bipartition
# class. These small targets certify upper bounds by pullback; a target
# exceeding 8/3 is not a counterexample unless independently realized.
ports = tuple(range(5))
hubs = (5,6)
cap = tuple(range(7,12))
edges = list(combinations(ports,2))
transforms = [tuple((a+d*i)%5 for i in ports) for a in ports for d in (1,-1)]
Ts = [()] + [(i,) for i in ports] + [(i,(i+2)%5) for i in ports]

def canon(s,F):
    images = []
    for perm in transforms:
        ss = sum(((s>>i)&1)<<perm[i] for i in ports)
        ff = tuple(sorted(tuple(sorted((perm[i],perm[j]))) for i,j in F))
        images.append((min(ss,31^ss),ff))
    return min(images)

def crossing(F):
    return any(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(F,2))

def target(s,F):
    g = nx.empty_graph(12)
    g.add_edge(*hubs)
    g.add_edges_from(F)
    for i in ports:
        if sum(i in e for e in F) < 2:
            g.add_edge(i,hubs[1-((s>>i)&1)])
    g.add_edges_from((cap[i],cap[(i+1)%5]) for i in ports)
    g.add_edges_from(zip(ports,cap))
    assert nx.is_bipartite(g.subgraph(range(7))) and not any(nx.triangles(g).values())
    return g

def ints(xs):
    fs = [Fraction(float(t)).limit_denominator(100000) for t in xs]
    d = lcm(*(x.denominator for x in fs))
    z = [int(x*d) for x in fs]
    k = gcd(*z)
    assert k>0 and min(z)>=0
    return [v//k for v in z]

def exact(g):
    vs = sorted(g)
    masks = sorted(sum(1<<v for v in I) for I in nx.find_cliques(nx.complement(g)))
    M = np.array([[(m>>v)&1 for v in vs] for m in masks],dtype=float)
    sol = linprog(-np.ones(len(vs)),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    assert sol.success,sol.message
    w = ints(sol.x)
    k = ints(-sol.ineqlin.marginals)
    law = [(m,t) for m,t in zip(masks,k) if t]
    assert all(not ((m>>a)&(m>>b)&1) for m,t in law for a,b in g.edges())
    hits = [sum(t for m,t in law if m>>v&1) for v in vs]
    den = sum(t for m,t in law)
    adj = [sum(1<<u for u in g[v] if u<7) for v in range(7)]
    @lru_cache(None)
    def mw(s):
        if not s:
            return 0
        b = s&-s
        x = b.bit_length()-1
        return max(mw(s^b),w[x]+mw((s^b)&~adj[x]))
    br = [sum(w[7+i] for i in T)+mw(127^sum(1<<i for i in T)) for T in Ts]
    A,W = max(br),sum(w)
    assert A*den == W*min(hits)
    return Fraction(W,A),dict(w=w,W=W,A=A,branches=br,law=law,den=den,hits=hits)

orbits = Counter()
for s in range(32):
    eligible = [(a,b) for a,b in edges if ((s>>a)^(s>>b))&1]
    for m in range(1<<len(eligible)):
        F = tuple(e for j,e in enumerate(eligible) if m>>j&1)
        if any(sum(i in e for e in F)>2 for i in ports):
            continue
        orbits[canon(s,F)] += 1

hist = Counter()
labelled = Counter()
worst = {}
unresolved = []
for (s,F),k in sorted(orbits.items()):
    g = target(s,F)
    q,cert = exact(g)
    c = "crossing" if crossing(F) else "noncrossing"
    hist[c,str(q)] += 1
    labelled[c,str(q)] += k
    if c not in worst or q>worst[c][0]:
        worst[c] = (q,s,F,cert)
    if c=="noncrossing" and q>Fraction(8,3):
        unresolved.append((s,F,str(q),max(dict(g.degree()).values())))

print("template orbits:",dict(sorted(hist.items())))
print("labelled assignments:",dict(sorted(labelled.items())))
for c,(q,s,F,cert) in worst.items():
    print("worst",c,"q",str(q),"part bits",s,"port edges",F,
          "hub degrees",[target(s,F).degree(x) for x in hubs],cert)
print("unresolved NONCROSSING templates (not witnesses):",unresolved)
if not unresolved:
    print("UNBOUNDED ORDER exclusion: every cofacial bipartite patch with five "
          "distinct ports of degree <=2 has capped chi_f <=",worst["noncrossing"][0])
```
