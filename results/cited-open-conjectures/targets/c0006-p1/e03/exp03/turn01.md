```python
from itertools import combinations as C
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

V = range(13)
pairs = list(C(V, 2))
idx = {p: i for i, p in enumerate(pairs)}
cycles = [[idx[a,b], idx[b,c], idx[c,d], idx[a,d]] for a,b,c,d in C(V,4)]
paths5 = [[idx[a,e], idx[b,e], idx[b,d], idx[c,d]] for a,b,c,d,e in C(V,5)]
cnf = [[-1-i for i in t] for t in cycles] + [[1+i for i in t] for t in paths5]
seed = sum(1 << i for i,(a,b) in enumerate(pairs) if b-a >= 4)
for a,b in [(3,5),(3,6),(10,13)]:
    seed |= 1 << idx[a-1,b-1]
for a,b in [(1,13),(2,6),(3,13)]:
    seed &= ~(1 << idx[a-1,b-1])

def bits(t):
    return sum(1 << i for i in t)

cycle_masks = [bits(t) for t in cycles]
path_masks = [bits(t) for t in paths5]
incident = [[c for c in cycle_masks if (c >> i) & 1] for i in range(78)]
def maximal_red(q):
    for i in range(78):
        if not (q >> i) & 1:
            z = q | (1 << i)
            if not any(z & c == c for c in incident[i]):
                q = z
    return q

# For doubled set M, a feasible placement with repeated ranks D and
# singleton ranks S contributes [D subset M] * 2^|S intersect M| copies.
# Expand this as sum_{T subset S} [D union T subset M].
groups = []
for r in range(4):
    edges, terms = [], []
    for u in C(V, 7-r):
        for d in C(u, r):
            t = [x for x in u for _ in range(1 + (x in d))]
            a,b,c,e,f,g,h = t
            edges.append([idx.get(p,78) for p in
                          [(a,h),(b,h),(b,g),(c,g),(c,f),(e,f)]])
            row = [bits(d)]
            for x in u:
                if x not in d:
                    row += [m | (1 << x) for m in row]
            terms.append(row)
    groups.append((np.array(edges, dtype=np.uint8), np.array(terms, dtype=np.int16)))

sizes = np.array([m.bit_count() for m in range(8192)])
masks8 = np.flatnonzero(sizes == 8)
assert len(masks8) == 1287
print("Weak placements by number of repeated ranks:", [len(e) for e,_ in groups])

def evaluate(q):
    assert not any(q & c == c for c in cycle_masks)
    assert all(q & p for p in path_masks)
    red = np.array([bool((q >> i) & 1) for i in range(78)] + [False])
    totals = np.zeros(8192, dtype=np.int64)
    for e,terms in groups:
        good = ~red[e].any(axis=1)
        if good.any():
            totals += np.bincount(terms[good].ravel(), minlength=8192)
    for i in V:
        halves = totals.reshape(-1, 2, 1 << i)
        halves[:,1,:] += halves[:,0,:]
    return totals

def direct(q, mask):
    blocks = [v for v in V for _ in range(1 + ((mask >> v) & 1))]
    n = len(blocks)
    R = [[False]*n for _ in range(n)]
    for i,j in C(range(n),2):
        a,b = blocks[i],blocks[j]
        R[i][j] = a != b and bool(q & (1 << idx[a,b]))
    rc = sum(R[a][b] and R[b][c] and R[c][d] and R[a][d]
             for a,b,c,d in C(range(n),4))
    ap = sum(not (R[a][g] or R[b][g] or R[b][f] or R[c][f] or R[c][e] or R[d][e])
             for a,b,c,d,e,f,g in C(range(n),7))
    return rc,ap

def ranks(m):
    return [v+1 for v in V if (m >> v) & 1]

def best8(totals):
    m = int(masks8[totals[masks8].argmin()])
    return int(totals[m]), m

totals = evaluate(seed)
sval, sm = best8(totals)
assert direct(seed,sm) == (0,sval)
print("Log seed: red bits", hex(seed), "surviving eight-masks",
      int((totals[masks8] == 0).sum()), "min/median/max blue copies",
      (sval, int(np.median(totals[masks8])), int(totals[masks8].max())),
      "minimizing ranks", ranks(sm), "max safe doubles", int(sizes[totals==0].max()),
      flush=True)

# Every quotient extends to a red-maximal one. Adding red edges while
# keeping the quotient MC4-free cannot introduce a blue AP7 in a blow-up.
# Thus blocking all subgraphs of each tested maximum gives exact coverage
# of the entire proposed family if the quotient solver finally returns UNSAT.
best = (sval, seed, sm)
max_hist, min_hist = Counter(), Counter()
nmax = 0
start = monotonic()
status = "partial"
with Minisat22(bootstrap_with=cnf) as solver:
    q = maximal_red(seed)
    while True:
        t = evaluate(q)
        val, m = best8(t)
        nmax += 1
        max_hist[int(sizes[t == 0].max())] += 1
        min_hist[val] += 1
        if val < best[0]:
            best = (val,q,m)
        if val == 0:
            status = "witness"
            break
        solver.add_clause([i+1 for i in range(78) if not ((q >> i) & 1)])
        if monotonic()-start > 185 or nmax >= 20000:
            break
        solver.conf_budget(180000)
        sat = solver.solve_limited()
        if sat is False:
            status = "exhaustive: residual quotient CNF UNSAT"
            break
        if sat is None:
            status = "partial: residual conflict budget"
            break
        q = maximal_red(bits(lit-1 for lit in solver.get_model() if lit > 0))

val,q,m = best
check = direct(q,m)
assert check == (0,val)
print("Status:", status, "; red-maximal quotients checked:", nmax,
      "; eight-mask tests on these:", nmax*1287)
print("Histogram of largest safe doubling-set size:", sorted(max_hist.items()))
print("Lowest ten distinct minima (blue AP7 count, number of maximal quotients):",
      sorted(min_hist.items())[:10])
print("Best quotient: bit i is red for edge i in lexicographic pairs of [13]:",
      hex(q), "; doubled ranks (1-based):", ranks(m),
      "; independent 21-vertex tuple counts (red MC4, blue AP7):", check)
```
