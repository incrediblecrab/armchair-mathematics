```python
from collections import Counter
from itertools import combinations, permutations
from functools import reduce
from operator import xor
from math import comb
import networkx as nx
import numpy as np

# Allow an arbitrary invertible linear identification between the Clebsch
# factors before optimizing the translate set. This strictly enlarges the
# host search of turn 10, without changing either abstract factor.
V = range(16)
A = (1, 2, 4, 8, 15)
def lin(basis, x):
    return reduce(xor, (basis[i] for i in range(4) if (x >> i) & 1), 0)

def circuit(C):
    return reduce(xor, C) == 0 and not any(
        reduce(xor, t) == 0 for t in combinations(C, 3))

circuits = {C for C in combinations(range(1,16), 5) if circuit(C)}
aut = [tuple(lin(p,x) for x in V) for p in permutations(A,4)]
assert len(set(aut)) == 120 and len(circuits) == 168
reps = []
while circuits:
    C = min(circuits)
    orb = {tuple(sorted(g[x] for x in C)) for g in aut}
    reps.append((C, len(orb)))
    circuits -= orb
print("relative circuit orbits", reps)

def maximal_sets(C):
    H = nx.Graph()
    H.add_nodes_from(V)
    H.add_edges_from((x,x^c) for x in V for c in C)
    return list(nx.find_cliques(nx.complement(H)))

# Scores are invariant under translation of T. Take just one representative
# per translation orbit, not all sets containing zero.
pop = np.array([s.bit_count() for s in range(65536)])
canonical = []
seen = set()
for s in range(1,65536):
    if s in seen:
        continue
    canonical.append(s)
    T = [x for x in V if (s>>x)&1]
    seen.update(sum(1 << (x^y) for x in T) for y in V)
ms = np.array(canonical, dtype=np.int32)
ind = ((ms[:,None] >> np.arange(16)) & 1).astype(np.int16)
FA = maximal_sets(A)
best = {b: 26 for b in range(1,17)}
wits = {}
for C, orbit_size in reps:
    FC = maximal_sets(C)
    rows = np.unique(np.array([
        [sum((x^t) in J for x in I) for t in V] for I in FA for J in FC
    ], dtype=np.int16), axis=0)
    scores = np.concatenate([(ind[i:i+256] @ rows.T).max(axis=1)
                             for i in range(0,len(ms),256)])
    for b in range(1,17):
        idx = np.flatnonzero(pop[ms] == b)
        i = idx[scores[idx].argmin()]
        if scores[i] < best[b]:
            best[b] = int(scores[i])
            wits[b] = (C, tuple(x for x in V if (int(ms[i]) >> x) & 1))
    print("C", C, "b=15 optimum", int(scores[pop[ms] == 15].min()))
for b in range(1,17):
    lo = (25*b+15)//16
    assert best[b] >= lo
    print(b, "all-host lower", lo, "affine Cayley minimum", best[b], "witness", wits[b])
```
