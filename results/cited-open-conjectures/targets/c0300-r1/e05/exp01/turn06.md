```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
import time

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Extend the bipartite-patch test to H admitting a homomorphism to C5.
# Keep the five ports separate. Every other vertex maps to its C5 color.
# A negative result for a compressed target is NOT a negative result for H.
deadline = time.monotonic() + 255
P = range(5)
D = [tuple((a+d*i)%5 for i in P) for a in P for d in (1,-1)]
edges = list(combinations(P,2))
T = [()] + [(i,) for i in P] + [(i,(i+2)%5) for i in P]

def canon_colors():
    seen = set()
    for c in product(P,repeat=5):
        if c in seen:
            continue
        seen.update(tuple(t[c[s[i]]] for i in P) for s in D for t in D)
        yield c

def targets(c):
    stab = [(s,t) for s in D for t in D if all(c[s[i]]==t[c[i]] for i in P)]
    eligible = [e for e in edges if (c[e[0]]-c[e[1]])%5 in (1,4)]
    seen = set()
    for mask in range(1<<len(eligible)):
        F = tuple(e for j,e in enumerate(eligible) if mask>>j&1)
        if any(a<x<b<y or x<a<y<b for (a,b),(x,y) in combinations(F,2)):
            continue
        deg = [sum(i in e for e in F) for i in P]
        if max(deg)>2 or len(F)==5:
            # A cycle using all five ports leaves no attachment to H minus the ports.
            continue
        if any(len(comp)>1 and all(deg[i]==2 for i in comp)
               for comp in nx.connected_components(nx.Graph(F))):
            continue
        # A port with one port neighbor has at most one nonport neighbor.
        # With no such neighbor either choice below still gives a target.
        leaves = [i for i in P if deg[i]==1]
        for signs in product((-1,1),repeat=len(leaves)):
            single = tuple((i,(c[i]+d)%5) for i,d in zip(leaves,signs))
            if (F,single) in seen:
                continue
            for s,t in stab:
                f = tuple(sorted(tuple(sorted((s[i],s[j]))) for i,j in F))
                u = tuple(sorted((s[i],t[y]) for i,y in single))
                seen.add((f,u))
            g = nx.empty_graph(15)
            g.add_edges_from(F)
            g.add_edges_from((5+i,5+(i+1)%5) for i in P)
            g.add_edges_from((10+i,10+(i+1)%5) for i in P)
            g.add_edges_from((i,10+i) for i in P)
            for i in P:
                if deg[i]==0:
                    g.add_edges_from((i,5+(c[i]+d)%5) for d in (-1,1))
            g.add_edges_from((i,5+y) for i,y in single)
            assert all((c[a] if a<5 else a-5)!=(c[b] if b<5 else b-5)
                       for a,b in g.edges() if a<10 and b<10)
            assert not any(nx.triangles(g).values())
            yield F,single,g

def integers(xs):
    fs = [Fraction(float(t)).limit_denominator(100000) for t in xs]
    d = lcm(*(f.denominator for f in fs))
    z = [int(f*d) for f in fs]
    k = gcd(*z)
    assert k and min(z)>=0
    return [t//k for t in z]

def exact(g):
    masks = sorted(sum(1<<v for v in I) for I in nx.find_cliques(nx.complement(g)))
    M = np.array([[(m>>v)&1 for v in range(15)] for m in masks],dtype=float)
    sol = linprog(-np.ones(15),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    assert sol.success,sol.message
    w = integers(sol.x)
    k = integers(-sol.ineqlin.marginals)
    law = [(m,j) for m,j in zip(masks,k) if j]
    assert all(not ((m>>a)&(m>>b)&1) for m,j in law for a,b in g.edges())
    hits = min(sum(j for m,j in law if m>>v&1) for v in g)
    den = sum(j for m,j in law)
    # Independent weight certificate by all 11 cap branches. For each
    # branch enumerate all independent subsets of the five ports, then
    # take the best remaining independent subset of the core C5.
    pn = [sum(1<<y for y in g[x] if y<5) for x in P]
    cn = [sum(1<<(y-5) for y in g[x] if 5<=y<10) for x in P]
    core = [(sum(1<<i for i in t),sum(w[5+i] for i in t)) for t in T]
    opts = []
    for m in range(32):
        S = [i for i in P if m>>i&1]
        if any(m&pn[i] for i in S):
            continue
        blocked = 0
        for i in S:
            blocked |= cn[i]
        opts.append((m,sum(w[i] for i in S)+max(b for a,b in core if not a&blocked)))
    br = [sum(w[10+i] for i in t)+max(b for a,b in opts if not a&sum(1<<i for i in t))
          for t in T]
    W,A = sum(w),max(br)
    assert A*den == W*hits
    return Fraction(W,A),dict(w=w,W=W,A=A,branches=br,law=law,den=den,min_hits=hits)

hist, unresolved, color_bounds = Counter(), Counter(), Counter()
bad_colors = []
examples = {}
completed = 0
cs = list(canon_colors())
print("port color words modulo the two dihedral actions:",len(cs),flush=True)
try:
    for c in cs:
        mx = Fraction(0)
        for F,single,g in targets(c):
            if time.monotonic()>deadline:
                raise TimeoutError
            q,cert = exact(g)
            hist[str(q)] += 1
            mx = max(mx,q)
            if q>Fraction(8,3):
                unresolved[len(F),str(q)] += 1
                eligible = max(dict(g.degree()).values())<=3 and nx.check_planarity(g)[0]
                if eligible:
                    print("STRICT ACTUAL GRAPH",sorted(g.edges()),"cap 10..14; ports 0..4",cert,flush=True)
                    raise SystemExit
                key = "compressed only"
            elif q==Fraction(8,3):
                key = "equality target"
            else:
                continue
            if key not in examples or q>examples[key][0]:
                examples[key] = (q,c,F,single,cert)
        completed += 1
        color_bounds[str(mx)] += 1
        if mx>Fraction(8,3):
            bad_colors.append(c)
except TimeoutError:
    print("INCOMPLETE; current color word may be only partly processed")
print("completed color words",completed,"of",len(cs),"exact target histogram",dict(hist))
print("worst target bound per completed color word",dict(color_bounds))
print("unresolved targets by (#port edges,chi_f)",dict(unresolved))
print("unresolved color words",bad_colors)
for k,(q,c,F,single,cert) in examples.items():
    print(k,"q",str(q),"colors",c,"port edges",F,"single neighbor colors",single,cert)
if completed==len(cs) and not bad_colors:
    print("ALL ORDERS: a connected C5-colorable patch with a noncrossing pentagon cap "
          "has fractional chromatic number at most",max(map(Fraction,color_bounds)))
```
