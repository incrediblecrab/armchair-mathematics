```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np
import networkx as nx

# Project a putative sole-crossing partition onto P, Q, and the other half O.
# Each triple records (number in L, number in S, number in R).
def triples(n):
    return [(l, s, n-l-s) for s in range(4) for l in range(n-s+1)]

stages = Counter()
needed = Counter()
for (lp, sp, rp), (lq, sq, rq), (lo, so, ro) in product(triples(6), triples(6), triples(12)):
    if not lp or not rq or sp+sq+so > 3:
        continue
    stages["endpoint and separator sizes"] += 1
    # In D-S, all of L reaches the tail within L, and the head reaches all
    # of R within R. O can enter this half only at Q and can be entered only from P.
    if (lo and not lq) or (ro and not rp):
        continue
    stages["port directions"] += 1
    # A vertex of P in R gets at most 5-lp arcs from P and one from Q.
    # A vertex of Q in L sends at most 5-rq arcs to Q and one to P.
    if (rp and 6-lp < 4) or (lq and 6-rq < 4):
        continue
    stages["within-bag degree bounds"] += 1
    # If L consists solely of P, size 1 cannot support the tail's outdegree 5;
    # at size 2 the OTHER vertex has at most 1+|S| out-neighbors. Dually for R.
    if (not lo and not lq and lp <= 2) or (not ro and not rp and rq <= 2):
        continue
    stages["all-high small sides excluded"] += 1
    assert lq and rp
    # Q intersect L must have >=4 distinct external out-neighbors; at most
    # sq lie in Q. P intersect R must have >=4 distinct external in-neighbors;
    # at most sp lie in P. No backward arc counts twice (L -> R is unique).
    nback = (4-sq) + (4-sp)
    needed[nback] += 1
    if nback <= 4:
        stages["four backward arcs suffice"] += 1
print("successive necessary-condition counts:", dict(stages), "final", stages["four backward arcs suffice"])
print("distinct backward arcs required on last nonempty stage:", sorted(needed.items()))
assert needed and min(needed) >= 5 and not stages["four backward arcs suffice"]

# Independent check on joined graphs, without partition pruning, SAT,
# a symmetry assumption, or the matching characterization.
V = range(24)
full = (1 << 24)-1
alive = np.array([full ^ sum(1 << v for v in s)
                  for k in range(4) for s in combinations(V,k)], dtype=np.uint32)
assert len(alive) == 2325
roots = alive & (~alive + np.uint32(1))

def reach(rows, starts):
    t = np.zeros((3,256), dtype=np.uint32)
    for i, mask in enumerate(rows):
        h = 1 << (i % 8)
        t[i//8, h:2*h] = t[i//8, :h] | mask
    z = starts & alive
    while True:
        w = (z | t[0,z & 255] | t[1,(z>>8) & 255] | t[2,z>>16]) & alive
        if np.array_equal(w,z):
            return w
        z = w

seeds = [
    [1112,180,154,2085,107,31,2818,1345,3648,3204,2944,1824],
    [106,53,51,23,3400,94,3840,2848,1665,3264,2436,1672],
]
perms = list(permutations(range(4)))
for seedno, masks in enumerate(seeds):
    half = {(i,j) for i,m in enumerate(masks) for j in range(12) if (m>>j)&1}
    back = [(x,y) for x,y in half if x>=6 and y<6]
    assert len(set(x for x,y in back)) == len(set(y for x,y in back)) == len(back) == 4
    core = half | {(y+12,x+12) for x,y in half}
    hist = Counter()
    for f,g in product(perms,repeat=2):
        E = core | {(i,12+f[i]) for i in range(4)} | {(18+i,6+g[i]) for i in range(4)}
        out,inc = [0]*24,[0]*24
        for x,y in E:
            assert x!=y
            out[x] |= 1<<y
            inc[y] |= 1<<x
        assert len(E)==108 and Counter((u.bit_count(),v.bit_count()) for u,v in zip(out,inc))=={(5,4):12,(4,5):12}
        if not (np.array_equal(reach(out,roots),alive) and np.array_equal(reach(inc,roots),alive)):
            hist["not strongly 4-connected"] += 1
            continue
        H = sorted((x,y) for x,y in E if x//12==y//12 and out[x].bit_count()==inc[y].bit_count()==5)
        assert len(H)==12
        def iscritical(x,y):
            rows = out.copy()
            rows[x] ^= 1<<y
            r = reach(rows,np.uint32(1<<x))
            return bool(np.any(((alive & (1<<x))!=0) & ((alive & (1<<y))!=0) & ((r & (1<<y))==0)))
        score = sum(iscritical(x,y) for x,y in H)
        hist[score] += 1
        if f==perms[0] and g==((1,2,3,0) if seedno else perms[0]):
            crit = {e for e in E if iscritical(*e)}
            print("specified wiring, seed",seedno,"critical arcs",len(crit),"/",len(E),"internal-heavy score",score)
            x,y = next(e for e in H if e not in crit)
            G = nx.DiGraph()
            G.add_edges_from(E-{(x,y)})
            paths = list(nx.node_disjoint_paths(G,x,y))[:4]
            interior = [v for path in paths for v in path[1:-1]]
            assert len(paths)==4 and len(set(interior))==len(interior)
            print("dispensability certificate for", (x,y), "four detours:", paths)
    print("seed",seedno,"all 576 labeled wiring pairs, score histogram:",dict(hist),flush=True)
    assert sum(hist.values())==576 and not any(isinstance(k,int) and k>0 for k in hist)
```
