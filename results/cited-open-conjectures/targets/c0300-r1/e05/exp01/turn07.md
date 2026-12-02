```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm
import time

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Resolve the ten failed C5-compressions using actual port incidences.
# A color-hub that meets three ports has no remaining neighbor; one
# that meets two ports has at most one remaining neighbor color.
deadline = time.monotonic() + 250
bound = Fraction(8, 3)
P = range(5)
D = [tuple((a+d*i)%5 for i in P) for a in P for d in (-1,1)]
words = [(0,0,0,2,2),(0,0,0,0,0),(0,0,0,0,2),(0,0,1,2,2),
         (0,0,1,3,3),(0,0,2,0,3),(0,0,2,1,3)]
T = [()] + [(i,) for i in P] + [(i,(i+2)%5) for i in P]
dirs = [((i-1)%5,(i+1)%5) for i in P]
allowed = [sum(1<<j for j in ds) for ds in dirs]
pairs = [list(combinations([i for i in P if m>>i&1],2)) for m in range(32)]
cross = [[any(a<x<b<y or x<a<y<b for a,b in ps for x,y in qs)
          for qs in pairs] for ps in pairs]

def clock():
    if time.monotonic() > deadline:
        raise TimeoutError

def int_ray(xs):
    fs = [Fraction(float(t)).limit_denominator(100000) for t in xs]
    d = lcm(*(f.denominator for f in fs))
    z = [int(f*d) for f in fs]
    k = gcd(*z)
    assert k and min(z)>=0
    return [t//k for t in z]

def graph(F,slots,groups):
    g = nx.empty_graph(15)
    g.add_edges_from(F)
    g.add_edges_from((10+i,10+(i+1)%5) for i in P)
    g.add_edges_from((i,10+i) for i in P)
    images = [[] for _ in P]
    for h in P:
        if groups[h] is None:
            mask = sum(1<<i for i in P if h in slots[i])
            types = [(5+h,mask,allowed[h])]
        else:
            types = [(5+h,0,allowed[h])]
            for m,ds in sorted(set(groups[h])):
                v = len(g)
                g.add_node(v)
                types.append((v,m,ds))
        for v,m,ds in types:
            images[h].append((v,ds))
            g.add_edges_from((v,i) for i in P if m>>i&1)
    for h in P:
        j = (h+1)%5
        g.add_edges_from((v,u) for v,ds in images[h] for u,dt in images[j]
                         if ds>>j&1 and dt>>h&1)
    return g

def branch(g,w):
    H = set(g)-set(range(10,15))
    adj = {v:sum(1<<u for u in g[v] if u in H) for v in H}
    full = sum(1<<v for v in H)
    @lru_cache(None)
    def mw(s):
        if not s:
            return 0
        b = s&-s
        x = b.bit_length()-1
        return max(mw(s^b),w[x]+mw((s^b)&~adj[x]))
    return [sum(w[10+i] for i in t)+mw(full^sum(1<<i for i in t)) for t in T]

@lru_cache(maxsize=24000)
def optimum(n,edges):
    clock()
    g = nx.empty_graph(n)
    g.add_edges_from(edges)
    masks = sorted(sum(1<<v for v in I) for I in nx.find_cliques(nx.complement(g)))
    M = np.array([[(m>>v)&1 for v in range(n)] for m in masks],dtype=float)
    sol = linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(M)),method="highs-ds")
    assert sol.success,sol.message
    w = int_ray(sol.x)
    k = int_ray(-sol.ineqlin.marginals)
    law = [(m,j) for m,j in zip(masks,k) if j]
    assert all(not ((m>>a)&(m>>b)&1) for m,j in law for a,b in edges)
    hits = min(sum(j for m,j in law if m>>v&1) for v in range(n))
    den = sum(j for m,j in law)
    br = branch(g,w)
    A,W = max(br),sum(w)
    assert A*den == W*hits
    if 8*A < 3*W and max(dict(g.degree()).values())<=3 and nx.check_planarity(g)[0]:
        assert not any(nx.triangles(g).values())
        print("STRICT ACTUAL GRAPH",dict(edges=edges,cap=tuple(range(10,15)),
              ports=tuple(P),w=w,W=W,A=A,branches=br),flush=True)
        raise SystemExit
    return Fraction(W,A)

def qgraph(F,slots,groups):
    g = graph(F,slots,groups)
    E = tuple(sorted(tuple(sorted(e)) for e in g.edges()))
    return optimum(len(g),E)

def base_templates(c):
    stab = [(s,t) for s in D for t in D if all(c[s[i]]==t[c[i]] for i in P)]
    eligible = [(a,b) for a,b in combinations(P,2) if c[a] in dirs[c[b]]]
    seen = set()
    for F in [()]+[(e,) for e in eligible]:
        ends = sorted(i for e in F for i in e)
        for ys in product(*(dirs[c[i]] for i in ends)):
            singles = tuple(zip(ends,ys))
            if (F,singles) in seen:
                continue
            for s,t in stab:
                f = tuple(sorted(tuple(sorted((s[i],s[j]))) for i,j in F))
                u = tuple(sorted((s[i],t[y]) for i,y in singles))
                seen.add((f,u))
            fixed = dict(singles)
            slots = tuple((fixed[i],) if i in fixed else dirs[c[i]] for i in P)
            yield F,slots

@lru_cache(None)
def partitions(slots):
    # Repeated occurrences at a port must go to distinct real vertices.
    states = {()}
    for i in slots:
        bit = 1<<i
        nxt = set()
        for blocks in states:
            nxt.add(tuple(sorted((*blocks,bit))))
            for k,m in enumerate(blocks):
                if not m&bit and m.bit_count()<3:
                    z = list(blocks)
                    z[k] |= bit
                    nxt.add(tuple(sorted(z)))
        states = nxt
    return tuple(sorted(b for b in states if not any(cross[x][y] for x,y in combinations(b,2))))

empty = (None,)*5
bad = []
for c in words:
    for F,base in base_templates(c):
        q = qgraph(F,base,empty)
        if q>bound:
            bad.append((c,F,base,q))
assert len(bad)==10, bad
print("Recovered ten unresolved original targets:",Counter(str(b[3]) for b in bad),flush=True)

leaves = Counter()
residual_example = None

def refine(F,slots,groups,occupied,order,depth=0):
    global residual_example
    q = qgraph(F,slots,groups)
    if q<=bound or not order:
        leaves[(depth,str(q))] += 1
        if q>bound and (residual_example is None or q>residual_example[0]):
            g = graph(F,slots,groups)
            residual_example = (q,tuple(slots),groups,sorted(g.edges()),
                                nx.check_planarity(g)[0],max(dict(g.degree()).values()))
        return q
    h,*tail = order
    at = tuple(i for i in P for y in slots[i] if y==h)
    mx = Fraction(0)
    for bs in partitions(at):
        if any(cross[a][b] for a in bs for b in occupied):
            continue
        choices = [((allowed[h],) if b.bit_count()==1 else
                    tuple(1<<y for y in dirs[h]) if b.bit_count()==2 else (0,))
                   for b in bs]
        variants = {tuple(sorted(zip(bs,ds))) for ds in product(*choices)}
        for variant in sorted(variants):
            new = list(groups)
            new[h] = variant
            mx = max(mx,refine(F,slots,tuple(new),occupied+bs,tail,depth+1))
    # No planar realization of the current data is another valid exclusion.
    return mx

completed = []
try:
    for c,F,base,raw in bad:
        clock()
        # Pad missing port incidences with private fictitious leaves; they can
        # be drawn next to their ports and deleted after pulling back a law.
        opts = [list(combinations_with_replacement(sorted(s),2)) if len(s)==2 else [s]
                for s in base]
        hist = Counter()
        top = Fraction(0)
        occupied = tuple((1<<a)|(1<<b) for a,b in F)
        for slots in product(*opts):
            clock()
            contacts = [sum(h in s for s in slots) for h in P]
            # With only one distinct incident port the unsplit hub dominates
            # every refinement; leaving it unsplit is always a safe upper bound.
            order = sorted((h for h in P if contacts[h]>=2),key=lambda h:(-contacts[h],h))
            q = refine(F,slots,empty,occupied,order)
            hist[str(q)] += 1
            top = max(top,q)
        completed.append((c,F,str(raw),str(top)))
        print("COMPLETE",c,F,"port neighbor options",base,"old",str(raw),
              "new upper bound",str(top),"by padded incidence assignment",dict(hist),flush=True)
except TimeoutError:
    print("INCOMPLETE current original template; only completed bounds are exhaustive",flush=True)
print("completed original templates",completed)
print("certified leaf targets by (colors split, exact chi_f)",dict(sorted(leaves.items())))
print("distinct target LP cache",optimum.cache_info())
if residual_example:
    print("largest residual compressed target, NOT a witness:",residual_example)
if len(completed)==10 and all(Fraction(row[3])<=bound for row in completed):
    print("ALL ORDERS: every connected C5-colorable patch on >=11 vertices "
          "with five distinct cofacial ports in cap order has capped chi_f <= 8/3.")
```
