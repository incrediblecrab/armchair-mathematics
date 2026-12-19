```python
from collections import Counter
from itertools import combinations
from math import comb
import networkx as nx

n = 36
full = (1 << n) - 1

def mask(xs):
    return sum(1 << x for x in xs)

def rot(a, s):
    return ((a << s) & full) | (a >> (n - s))

def points(a):
    return [i for i in range(n) if (a >> i) & 1]

graphs = []
graph_hist = Counter()
for g in nx.graph_atlas_g():
    if len(g) != 7 or g.number_of_edges() != 9:
        continue
    E = tuple(mask(e) for e in g.edges())
    R = {127 ^ (e | f) for e, f in combinations(E, 2) if not e & f}
    assert R
    common = 127
    for r in R:
        common &= r
    graph_hist[len(R)] += 1
    graphs.append((E, R, common))

m = min(graph_hist)
print("Graph classes by number of distinct forced triples:", sorted(graph_hist.items()))
print("Minimum:", m, "classes at minimum:",
      [(list(E), points(common)) for E, R, common in graphs if len(R) == m], flush=True)

# Every forced intersection has exactly ten points. Normalize B to one
# such intersection. Then B contains C and at least m-1 other shifts of C.
# Since 7 is invertible mod 36, sum(C)=0 selects exactly one translate.
cores = shortlisted = qualifying_cores = models = 0
types = Counter()
examples = {}
for first in combinations(range(n - 1), 6):
    last = -sum(first) % n
    if last <= first[-1]:
        continue
    cores += 1
    C = mask(first) | (1 << last)
    near = [D for s in range(1, n)
            if ((D := rot(C, s)) | C).bit_count() <= 10]
    if len(near) < m - 1:
        continue
    shortlisted += 1
    unions = {C}
    # Increasing-index combinations avoid counting one shift twice.
    unions.clear()
    for shifts in combinations(near, m - 1):
        U = C
        for D in shifts:
            U |= D
            if U.bit_count() > 10:
                break
        else:
            unions.add(U)
    Bs = {U | mask(extra) for U in unions
          for extra in combinations(points(full ^ U), 10 - U.bit_count())}
    any_model = False
    for B in Bs:
        orbit = {rot(B, s) for s in range(n)}
        petals = {D ^ C for D in orbit if (D & C) == C}
        if len(petals) < m:
            continue
        any_model = True
        models += 1
        common, support = full, 0
        for r in petals:
            common &= r
            support |= r
        K = C | common
        coset9 = K.bit_count() == 9 and rot(K, 4) == K
        key = (len(petals), common.bit_count(), support.bit_count(), coset9)
        types[key] += 1
        examples.setdefault(key, (points(C), points(B), [points(r) for r in sorted(petals)]))
    qualifying_cores += any_model

assert n * cores == comb(n, 7)
print("Normalized cores, overlap-shortlisted cores, qualifying cores, (C,B) models:",
      cores, shortlisted, qualifying_cores, models)
print("Types (#distinct residual triples, common size, union size, C+common is 9-coset):",
      sorted(types.items()))
for k, v in examples.items():
    print("Example:", k, v)
print("Graph classes whose forced triples share two vertices:",
      [(list(E), len(R), points(common)) for E, R, common in graphs
       if common.bit_count() >= 2])
```
