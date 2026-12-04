```python
from itertools import combinations, product, pairwise, islice
from time import monotonic
from math import comb
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Minisat22

start = monotonic()
deadline = start + 255
classes = [(0,3,4), (7,8,9,10,12), (11,14,15), (13,16,17,18,19),
           (21,24,26), (20,22,23,25), (1,2,5,6)]
cl = {v: i for i, group in enumerate(classes) for v in group}
V = sorted(cl.keys() - {3,13,20})
n = len(V)
edges = list(combinations(V, 2))
assert (n, len(edges)) == (24, 276)
idx = {edge: i for i, edge in enumerate(edges, 1)}
def eid(u, v):
    return idx[min(u,v), max(u,v)]

seed = [False] + [(cl[u]-cl[v]) % 7 in (0,1,6) for u,v in edges]
redlit = [0] + [-i if seed[i] else i for i in range(1,277)]
S = sorted(classes[1] + classes[2])
rank = (0,7,1,6,2,5,3,4)
def path_on_S(order):
    return {eid(S[a], S[b]) for a,b in pairwise(order)}
P = path_on_S(rank)
Q = path_on_S(tuple(7-a for a in rank))
branches = [(x,) for x in sorted(P & Q)] + list(product(sorted(P-Q), sorted(Q-P)))
assert len(branches) == 13 and all(seed[x] for x in P | Q)

def independent_counts(flips):
    flipset = {edges[i-1] for i in flips}
    M = np.zeros((n,n), dtype=bool)
    for i,j in combinations(range(n), 2):
        u,v = V[i],V[j]
        d = abs(cl[u]-cl[v])
        M[i,j] = M[j,i] = (d in (0,1,6)) ^ ((u,v) in flipset)
    counts = [0,0,0]
    totals = []
    for k in (8,4):
        it = combinations(range(n), k)
        total = 0
        while batch := list(islice(it, 16384)):
            X = np.array(batch, dtype=np.intp)
            total += len(batch)
            if k == 8:
                for h, order in enumerate((rank, tuple(7-i for i in rank))):
                    T = X[:,order]
                    counts[h] += int(M[T[:,:-1],T[:,1:]].all(axis=1).sum())
            else:
                counts[2] += int((~M[X,np.roll(X,-1,axis=1)]).all(axis=1).sum())
        totals.append(total)
    assert totals == [735471,10626]
    return counts

assert independent_counts([]) == [1,1,0]
E = [[eid(u,v) if u != v else 0 for v in V] for u in V]
perims = np.array([(E[a][b], E[b][c], E[c][d], E[d][a])
                   for a,b,c,d in combinations(range(n),4)], dtype=np.int16)
bits = [1 << i for i in range(n)]
below = [(1 << i)-1 for i in range(n)]
above = [((1 << n)-1) ^ ((1 << (i+1))-1) for i in range(n)]
between = [[above[min(i,j)] & below[max(i,j)] for j in range(n)] for i in range(n)]
def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def red_witnesses(col):
    nbr = [sum(bits[j] for j in range(n) if col[E[i][j]]) for i in range(n)]
    hi = [nbr[i] & above[i] for i in range(n)]
    lo = [nbr[i] & below[i] for i in range(n)]
    levels = {2: (hi,lo)}
    for t in range(3,9):
        oldhi,oldlo = levels[t-1]
        lower_limit,upper_limit = [0]*n,[0]*n
        for v in range(n):
            if oldlo[v]:
                lower_limit[oldlo[v].bit_length()-1] |= bits[v]
            if oldhi[v]:
                upper_limit[(oldhi[v] & -oldhi[v]).bit_length()-1] |= bits[v]
        h,l = [0]*n,[0]*n
        active = 0
        for u in reversed(range(n)):
            h[u] = hi[u] & active
            active |= lower_limit[u]
        active = 0
        for u in range(n):
            l[u] = lo[u] & active
            active |= upper_limit[u]
        levels[t] = (h,l)

    def extend(prev, v, t, direction, path):
        for w in members(levels[t][direction][v] & between[prev][v]):
            p = path + (E[v][w],)
            if t == 2:
                yield p
            else:
                yield from extend(v,w,t-1,1-direction,p)
    for direction in (0,1):
        for u in range(n):
            for v in members(levels[8][direction][u]):
                yield from islice(extend(u,v,7,1-direction,(E[u][v],)), 12)

assert {frozenset(p) for p in red_witnesses(seed)} == {frozenset(P),frozenset(Q)}
base = np.array(seed, dtype=bool)
initial = [[-redlit[e] for e in p] for p in (P,Q)]
for e in sorted(P | Q):
    p,q = edges[e-1]
    for i,j in product(classes[6],classes[4]):
        assert i < p < q < j
        initial.append([redlit[k] for k in (eid(i,p), e, eid(q,j), eid(i,j))])

def search():
    cap = 48
    with ITotalizer(lits=list(range(1,277)), ubound=cap, top_id=276) as card:
        with Minisat22(bootstrap_with=card.cnf.clauses + initial) as sat:
            last = None
            for radius in range(4,cap+1):
                candidates = cuts = 0
                for branch_no,branch in enumerate(branches):
                    assumptions = [-card.rhs[radius], *branch]
                    while monotonic() < deadline:
                        sat.conf_budget(2000)
                        result = sat.solve_limited(assumptions=assumptions)
                        if result is None:
                            continue
                        if not result:
                            break
                        flips = [x for x in sat.get_model() if 1 <= x <= 276]
                        assert len(flips) <= radius and set(branch) <= set(flips)
                        col = base.copy()
                        col[flips] = ~col[flips]
                        blue = perims[~col[perims].any(axis=1)]
                        red = list(red_witnesses(col.tolist()))
                        if not len(blue) and not red:
                            counts = independent_counts(flips)
                            assert counts == [0,0,0], counts
                            print("SURVIVOR; original-label flips:", [edges[i-1] for i in flips],
                                  "independent counts:", counts, flush=True)
                            return
                        for path in red:
                            sat.add_clause([-redlit[e] for e in path])
                        for cycle in blue:
                            sat.add_clause([redlit[e] for e in cycle])
                        candidates += 1
                        cuts += len(red)+len(blue)
                    else:
                        print("STOP; largest fully excluded radius:", last,
                              "next radius:", radius, "completed branches:", branch_no, flush=True)
                        return
                last = radius
                print("EXCLUDED", radius, "branches", len(branches), "models", candidates,
                      "cuts", cuts, "seconds", round(monotonic()-start,1), flush=True)
search()
```
