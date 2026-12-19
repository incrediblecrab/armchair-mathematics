```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

V = tuple(range(13))
edges = [(u, v) for u, v in combinations(V, 2) if v-u in (1, 5, 8, 12)]
bit = {e: 1 << i for i, e in enumerate(edges)}
parent = (1 << len(edges)) - 1
assert len(edges) == 26

def edge_list(F):
    return [e for e in edges if F & bit[e]]

def graph(F):
    G = nx.Graph()
    G.add_nodes_from(V)
    G.add_edges_from(edge_list(F))
    return G

def matchings(S):
    if not S:
        yield 0
        return
    u = min(S)
    for v in sorted(S - {u}):
        if (u, v) in bit:
            for tail in matchings(S - {u, v}):
                yield bit[u, v] | tail

class IsoClasses:
    def __init__(self):
        self.buckets = defaultdict(list)
        self.reps = []

    def find(self, F, insert=False):
        G = graph(F)
        key = (F.bit_count(), nx.weisfeiler_lehman_graph_hash(G))
        for R, H in self.buckets[key]:
            if nx.is_isomorphic(G, H):
                return R
        if insert:
            self.buckets[key].append((F, G))
            self.reps.append(F)
            return F
        return None

@cache
def planar(F):
    return nx.check_planarity(graph(F))[0]

# Multiplication by 5 cycles 1,5,12,8, giving two endpoint-pair orbits.
bases = IsoClasses()
construction = {}
for a, b in [(1, 5), (1, 12)]:
    ms = list(matchings(set(V) - {0, a, b}))
    print("path endpoints", (a, b), "perfect matchings", len(ms))
    for m in ms:
        B = parent ^ (bit[0, a] | bit[0, b] | m)
        assert sorted(dict(graph(B).degree()).values()) == [2] + [3]*12
        construction[B] = ((a, b), edge_list(m))
        bases.find(B, insert=True)
print("base isomorphism classes", len(bases.reps))

# First retain every planar graph maximal within its own base's deletion search.
local_masks = set()
for B in bases.reps:
    if planar(B):
        local_masks.add(B)
        continue
    deletions = [bit[e] for e in edge_list(B)]
    nonplanar_singles = []
    for d in deletions:
        if planar(B ^ d):
            local_masks.add(B ^ d)
        else:
            nonplanar_singles.append(d)
    for d, e in combinations(nonplanar_singles, 2):
        F = B ^ d ^ e
        if planar(F):
            local_masks.add(F)

local = IsoClasses()
for F in sorted(local_masks):
    local.find(F, insert=True)

# Also distinguish maximality across different bases, allowing relabeling.
dominated = set()
for F in local.reps:
    ds = [bit[e] for e in edge_list(F)]
    for k in range(1, F.bit_count() - 17 + 1):
        for removed in combinations(ds, k):
            R = local.find(F ^ sum(removed))
            if R is not None:
                dominated.add(R)
global_max = set(local.reps) - dominated
for label, family in [("per-base maximal", local.reps), ("globally maximal", global_max)]:
    print(label, "classes by extra deletions",
          sorted(Counter(19-F.bit_count() for F in family).items()), flush=True)

masks = np.arange(1 << 13, dtype=np.int64)
A = ((masks[:, None] >> np.arange(13)) & 1).astype(np.int8)
vertices = [tuple(v for v in V if m & (1 << v)) for m in range(1 << 13)]
conflicts = np.zeros(1 << 13, dtype=np.int64)
for (u, v), d in bit.items():
    conflicts[(A[:, u] & A[:, v]).astype(bool)] |= d
assert max(len(vertices[i]) for i in np.flatnonzero(conflicts == 0)) == 4

def integer_ratio(xs):
    qs = [Fraction(float(x)).limit_denominator(10**6) for x in xs]
    assert min(qs) >= 0 and sum(qs) == 1
    den = lcm(*(x.denominator for x in qs))
    ns = [int(x * den) for x in qs]
    divisor = gcd(*ns)
    return [x // divisor for x in ns]

def solve(F):
    inds = np.flatnonzero((conflicts & F) == 0)
    rows = np.column_stack((A[inds], -np.ones(len(inds))))
    lp = linprog([0]*13 + [1], A_ub=rows, b_ub=np.zeros(len(inds)),
                 A_eq=[[1]*13 + [0]], b_eq=[1], bounds=(0, None),
                 method="highs-ds")
    assert lp.success, lp.message
    W = integer_ratio(lp.x[:13])
    counts = integer_ratio(-lp.ineqlin.marginals)
    dist = [(int(i), c) for i, c in zip(inds, counts) if c]
    max_weight = max(sum(W[v] for v in vertices[i]) for i in inds)
    cover = [sum(c for i, c in dist if i & (1 << v)) for v in V]
    M = Fraction(max_weight, sum(W))
    # The weights give an upper bound on the minimum M; the distribution
    # gives a lower bound. Only exact equality certifies an optimum.
    assert M == Fraction(min(cover), sum(counts)), (F, W, dist, cover)
    alpha = max(len(vertices[i]) for i in inds)
    return M, alpha, W, max_weight, dist, cover

answers = {F: solve(F) for F in local.reps}
for label, family in [("per-base maximal", local.reps), ("globally maximal", global_max)]:
    print(label, "exact M histogram",
          [(str(m), n) for m, n in sorted(Counter(answers[F][0] for F in family).items())])
    print(label, "alpha histogram", sorted(Counter(answers[F][1] for F in family).items()))
for k in range(3):
    fam = [F for F in global_max if 19-F.bit_count() == k]
    if fam:
        print("extra deletions", k, "global classes", len(fam),
              "M range", min(answers[F][0] for F in fam), max(answers[F][0] for F in fam))

F = min(global_max, key=lambda G: (answers[G][0], sum(c for _, c in answers[G][4]),
                                   sum(answers[G][2]), G))
M, alpha, W, max_weight, dist, cover = answers[F]
B = next(B for B in construction if (F & B) == F)
ok, embedding = nx.check_planarity(graph(F))
assert ok
embedding.check_structure()
print("WORST: M", M, "chi_f", 1/M, "M minus 3/8", M-Fraction(3, 8), "alpha", alpha)
print("path endpoints and matching", construction[B], "extra deletions", edge_list(B ^ F))
print("edges", edge_list(F))
print("integer vertex weights", W, "total", sum(W), "maximum independent weight", max_weight)
print("distribution (independent set, multiplicity)", [(vertices[i], c) for i, c in dist])
print("per-vertex counts", cover, "out of", sum(c for _, c in dist))
print("planar clockwise rotations", embedding.get_data())
```
