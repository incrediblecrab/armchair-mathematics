```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F

import networkx as nx
import numpy as np
from scipy.optimize import linprog

codes = [
    "OqMB?KO?G@?A?B?@?AO?B", "OqMB?KO?GP?A?B?@?AO?B",
    "OhcGGc@?GCc@@@O?_?K?@", "OhcGGc@?G?_@?`?C__K@@",
    "OhcGGc@GI?_@?H?___K?H", "OhcGKCO@GA_@O@??c?G@H",
]
cores = [nx.from_graph6_bytes(s.encode()) for s in codes]
rim = range(16, 21)
C = [j for j in range(32) if all(not (j >> i & j >> ((i+1)%5) & 1) for i in range(5))]
allow = [[j for j in C if not j & b] for b in range(32)]
loss = [2-max(map(int.bit_count, js)) for js in allow]

def integers(vals):
    q = [F(float(t)).limit_denominator(10**6) for t in vals]
    d = math.lcm(*(t.denominator for t in q))
    return d, [int(d*t) for t in q]

def matrix(ss, n):
    return ((np.array(ss, dtype=np.int64)[None,:] >>
             np.arange(n, dtype=np.int64)[:,None]) & 1).astype(float)

def wt(s, w):
    return sum(k for i,k in enumerate(w) if s >> i & 1)

def prune_probs(values):
    ix = np.flatnonzero(values > 1e-10)
    den, nums = integers(values[ix])
    assert min(nums) > 0
    return den, list(zip(map(int, ix), nums))

def cover(supp, n):
    return [sum(k for s,k in supp if s >> i & 1) for i in range(n)]

def orderings(ext):
    a, *tail = sorted(ext)
    for t in it.permutations(tail):
        if t[0] < t[-1]:
            yield (a,)+t

def build(H, order):
    R = H.copy()
    nx.add_cycle(R, rim)
    R.add_edges_from(zip(rim,order))
    return R

boundary = []
hist = Counter()
for ci,G in enumerate(cores):
    planar = 0
    for b in G:
        if G.degree(b) != 3:
            continue
        for a,c in it.combinations(sorted(G[b]), 2):
            D = (a,b,c)
            ext = (set(G[a]) | set(G[b]) | set(G[c])) - set(D)
            if G.degree(a)!=3 or G.degree(c)!=3 or G.has_edge(a,c) or len(ext)!=5:
                continue
            vs = sorted(set(G)-set(D))
            H = G.subgraph(vs).copy()
            ss = [0]
            for i,v in enumerate(vs):
                neighbors = sum(1<<vs.index(u) for u in H[v])
                ss += [s | (1<<i) for s in ss if not s & neighbors]
            A = np.vstack([np.ones(len(ss)),matrix(ss,13)])
            for order in orderings(ext):
                R = build(H,order)
                # Testing all planar matchings also covers face orders that
                # might become possible only after deleting the original path.
                if not nx.check_planarity(R)[0]:
                    continue
                planar += 1
                bits = [1<<vs.index(v) for v in order]
                blocked = [sum(1<<i for i,t in enumerate(bits) if t&s) for s in ss]
                costs = [loss[z] for z in blocked]
                r = linprog(costs, A_eq=A, b_eq=[1]+[3/8]*13, method="highs-ds")
                assert r.success
                den, x = prune_probs(r.x)
                sup = [(ss[i],z) for i,z in x]
                assert sum(z for _,z in x)==den and all(8*k==3*den for k in cover(sup,13))
                deficit = F(sum(costs[i]*z for i,z in x),den)
                if deficit:
                    d, y = integers(r.eqlin.marginals)
                    assert all(y[0]+wt(s,y[1:])<=d*k for s,k in zip(ss,costs))
                    assert F(8*y[0]+3*sum(y[1:]),8*d)==deficit

                labels = vs+list(rim)
                index = {v:i for i,v in enumerate(labels)}
                ms = [sum(1<<index[v] for v in S) for S in nx.find_cliques(nx.complement(R))]
                f = linprog(np.ones(len(ms)), A_ub=-matrix(ms,18),
                            b_ub=-np.ones(18), method="highs-ds")
                assert f.success
                den, x = prune_probs(f.x)
                sup = [(ms[i],k) for i,k in x]
                assert min(cover(sup,18))>=den
                chi = F(sum(k for _,k in x),den)
                dw, w = integers(-f.ineqlin.marginals)
                rw = [max(wt(j,w[13:]) for j in js) for js in allow]
                aw = max(wt(s,w[:13])+rw[z] for s,z in zip(ss,blocked))
                assert min(w)>=0 and aw==dw and F(sum(w),aw)==chi
                alpha = max(s.bit_count()+2-k for s,k in zip(ss,costs))
                hist[deficit,chi,alpha] += 1
                if chi>F(8,3):
                    print("FAIL: core, D, rim terminals, weight labels, w, alpha_w:",
                          codes[ci],D,order,labels,w,aw,flush=True)
                    raise SystemExit
                if deficit==F(1,8):
                    boundary.append((ci,D,order,R))
    print("core",ci,"planar path matchings (modulo rim dihedral symmetry)",planar,flush=True)

print("path joint histogram (minimum deficit, chi_f, alpha, count):",
      [(str(d),str(q),k,v) for (d,q,k),v in sorted(hist.items())])
print("boundary placements:",[(ci,D,t) for ci,D,t,_ in boundary])
if boundary:
    rep = boundary[0][3]
    print("boundary graphs all isomorphic:",all(nx.is_isomorphic(rep,R) for _,_,_,R in boundary))

G = cores[3]
D = (0,4,3)
vs = sorted(set(G)-set(D))
order = (1,2,7,5,15)
H = G.subgraph(vs)
R = build(H,order)
tight = R.subgraph(set(R)-{1,2})
print("example host edge list",sorted(tuple(sorted(e)) for e in H.edges))
print("example induced tight graph matches core indices",
      [i for i,g in enumerate(cores) if nx.is_isomorphic(g,tight)])
ss = [0]
labels = vs+list(rim)
for i,v in enumerate(labels):
    if v in {1,2}:
        continue
    nb = sum(1<<labels.index(u) for u in tight[v])
    ss += [s | (1<<i) for s in ss if not s&nb]
print("example induced graph independent set counts by size",sorted(Counter(s.bit_count() for s in ss).items()))

atoms = [164518,165034,149801,76370,76370,20821,87177,46342]
masks = []
for i in range(18):
    colors = [j for j,s in enumerate(atoms) if s>>i&1]
    assert len(colors)>=3
    masks.append(sum(1<<j for j in colors[:3]))
assert all(not masks[labels.index(u)]&masks[labels.index(v)] for u,v in R.edges)
losses = [loss[sum(1<<i for i,v in enumerate(order) if masks[labels.index(v)]>>j&1)]
          for j in range(8)]
print("example exact 3-of-8 masks in order",labels,":",masks,"host losses",losses)
```
