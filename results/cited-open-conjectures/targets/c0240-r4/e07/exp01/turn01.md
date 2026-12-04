```python
from collections import Counter
from itertools import combinations
from math import gcd
import networkx as nx
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def mask(points):
    return sum(1 << x for x in points)

def rotate(x, t, m):
    return ((x << t) | (x >> (m - t))) & ((1 << m) - 1)

class Base:
    def __init__(self, m, B):
        self.m, self.B, self.b = m, B, B.bit_count()
        self.blocks = [rotate(B, t, m) for t in range(m)]
        self.p = [0] * (1 << m)
        full = (1 << m) - 1
        for t, A in enumerate(self.blocks):
            free = full ^ A
            u = free
            while True:
                self.p[A | u] |= 1 << t
                if not u:
                    break
                u = (u - 1) & free
        self.w = Counter(self.p)
        self.r = (1 << self.b) - 1

    def optimize(self, L):
        L = sorted(set(L))
        assert L and all(a & b for i, a in enumerate(L) for b in L[i:])
        R = sorted(self.w)
        profit = self.r * sum(self.w[a] for a in L)
        if profit <= self.w[0]:
            return 0, [], "zero-profile bound"
        nr = 1 + len(L)
        sink = nr + len(R)
        rows, cols, caps = [], [], []
        def edge(u, v, c):
            rows.append(u)
            cols.append(v)
            caps.append(c)
        for i, a in enumerate(L, 1):
            edge(0, i, self.r * self.w[a])
            for j, b in enumerate(R, nr):
                if not a & b:
                    edge(i, j, profit + 1)
        for j, b in enumerate(R, nr):
            edge(j, sink, self.w[b])
        G = coo_matrix((np.array(caps, dtype=np.int64), (rows, cols)),
                       shape=(sink + 1, sink + 1)).tocsr()
        f = maximum_flow(G, 0, sink)
        val = profit - int(f.flow_value)
        chosen = []
        if val:
            residual = G - f.flow
            residual.eliminate_zeros()
            reach = set(breadth_first_order(residual, 0, return_predecessors=False))
            chosen = [a for i, a in enumerate(L, 1) if i in reach]
            self.verify_win(chosen, val)
        return val, chosen, "min-cut"

    def verify_win(self, chosen, val):
        select = set(chosen)
        # Rebuild from literal translates, not the profile-generation loop.
        blocks = [mask((x+t) % self.m for x in range(self.m) if self.B >> x & 1)
                  for t in range(self.m)]
        universe = np.arange(1 << self.m, dtype=np.int64)
        hit = np.zeros(len(universe), dtype=bool)
        profile = np.zeros(len(universe), dtype=np.int64)
        for t, A in enumerate(blocks):
            contained = (universe & A) == A
            hit |= contained
            profile += contained.astype(np.int64) << t
        inside = np.isin(profile, list(select))
        good = np.ones(len(universe), dtype=bool)
        for s in universe[inside]:
            good &= hit[universe & s]
        assert np.all(good[inside])  # includes diagonal pairs
        ni, nn = int(inside.sum()), int((~good).sum())
        assert self.r * ni - nn == val > 0
        odd_count = int(((universe & blocks[0]) == blocks[0]).sum())
        doubled = ni * len(universe) + int((good & ~inside).sum()) * odd_count
        assert doubled - (1 << (2*self.m-self.b)) == odd_count * val
        print("WIN m,B-mask,selected-profile-masks,I,N,doubled,principal:",
              self.m, self.B, chosen, ni, nn, doubled, 1 << (2*self.m-self.b),
              flush=True)
        raise SystemExit

    def census(self):
        G = nx.Graph()
        P = sorted(set(self.p) - {0})
        G.add_nodes_from(P)
        G.add_edges_from((a, b) for a, b in combinations(P, 2) if a & b)
        stats = Counter()
        for L in nx.find_cliques(G):
            val, _, method = self.optimize(L)
            assert val == 0
            stats[method] += 1
            if sum(self.w[p] for p in L) == 1 << (self.m-self.b):
                common = (1 << self.m) - 1
                for p in L:
                    common &= p
                stats["principal ties" if common else "nonprincipal ties"] += 1
        return stats

for m, B, predicate in [
    (7, 127 ^ mask([0,1,3]), lambda s: s.bit_count() >= 6),
    (14, mask([0,2,4,8]), lambda s: (s & mask(range(0,14,2))).bit_count() >= 6),
    (18, mask([0,3,6,9,12,15,1]),
     lambda s: (s & mask(range(0,18,3))) == mask(range(0,18,3))
               and (s & mask([1,4,7,10,13])).bit_count() >= 3)
]:
    base = Base(m, B)
    for name, pred in [("principal", lambda s: s & B == B), ("nonprincipal", predicate)]:
        members = [s for s in range(1 << m) if pred(s)]
        L = set(base.p[s] for s in members)
        saturated = sum(base.w[p] for p in L)
        assert saturated == len(members)
        nn = sum(w for q, w in base.w.items() if any(not (p & q) for p in L))
        val, _, method = base.optimize(L)
        print("template m,B-mask,type,profiles,I,N,full-score,optimum,method:",
              m, B, name, len(L), saturated, nn, base.r*saturated-nn, val, method,
              flush=True)

for m in range(6, 11):
    full = (1 << m) - 1
    units = [a for a in range(1,m) if gcd(a,m) == 1]
    seen, stats = set(), Counter()
    for d in range(2, min(4,m-4)+1):
        for points in combinations(range(m), d):
            D = mask(points)
            if D in seen:
                continue
            orbit = {rotate(mask(a*x % m for x in points), t, m)
                     for a in units for t in range(m)}
            seen.update(orbit)
            stats["affine classes"] += 1
            stats["labelled B"] += len(orbit)
            stats.update(Base(m, full ^ D).census())
    print("exhaustive m, b>=4, 2<=m-b<=4:", m, dict(stats), flush=True)
```
