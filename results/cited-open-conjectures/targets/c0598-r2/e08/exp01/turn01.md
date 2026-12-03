```python
from itertools import combinations, permutations, islice
from collections import Counter
import numpy as np
from pysat.solvers import Solver

V = list(combinations(range(1, 8), 3))
n = len(V)
A = np.array([[set(x).isdisjoint(y) for y in V] for x in V], dtype=np.uint16)
assert n == 35 and np.all(A.sum(axis=1) == 4)

pairs = list(combinations(range(6), 2))
edgebit = {(i, j): 1 << h for h, (i, j) in enumerate(pairs)}
paths = {
    sum(edgebit[min(i, j), max(i, j)] for i, j in zip(p, p[1:]))
    for p in permutations(range(6)) if p[0] < p[-1]
}
assert len(paths) == 360

# Invert the switch: a local graph g switches to path p under b iff g=p XOR cut(b).
bad = [[] for _ in range(1 << 15)]
for b in range(0, 64, 2):  # local vertex 0 has bit zero
    cut = sum(edgebit[i, j] for i, j in pairs if ((b >> i) ^ (b >> j)) & 1)
    for p in paths:
        bad[p ^ cut].append(b)
multiplicity = np.array(list(map(len, bad)), dtype=np.int16)
ispath = np.zeros(1 << 15, dtype=bool)
ispath[list(paths)] = True

constraints = []
hist = Counter()
unswitched = 0
sixsets = combinations(range(n), 6)
while batch := list(islice(sixsets, 16384)):
    S = np.array(batch, dtype=np.intp)
    g = np.zeros(len(batch), dtype=np.uint16)
    for h, (i, j) in enumerate(pairs):
        g |= A[S[:, i], S[:, j]] << h
    m = multiplicity[g]
    hist.update({i: int(c) for i, c in enumerate(np.bincount(m)) if c})
    unswitched += int(ispath[g].sum())
    for k in np.flatnonzero(m):
        vertices = batch[k]
        support = sum(1 << i for i in vertices)
        for b in bad[g[k]]:
            clause = tuple(-(v+1) if b >> j & 1 else v+1 for j, v in enumerate(vertices))
            constraints.append((support, clause))

print("six-sets by number of forbidden patterns modulo complement:", sorted(hist.items()))
print("unswitched induced P6 count:", unswitched)
print("six-sets tested:", sum(hist.values()), "path clauses before fixing b_123:", 2*len(constraints), flush=True)

def solve_on(vertices):
    mask = sum(1 << i for i in vertices)
    with Solver(name="g4") as s:
        s.add_clause([-(min(vertices)+1)])
        for support, c in constraints:
            if support & mask == support:
                s.add_clause(c)
                s.add_clause([-x for x in c])
        if not s.solve():
            return None
        return {x-1 for x in s.get_model() if x > 0 and x-1 in vertices}

core = set(range(n))
shore = solve_on(core)
if shore is None:
    print("All 2^34 unrestricted cuts excluded by P6 alone.", flush=True)
    for i in reversed(range(n)):
        trial = core - {i}
        if solve_on(trial) is None:
            core = trial
    print("Deletion-minimal vertex obstruction:", ["".join(map(str, V[i])) for i in sorted(core)])
    print("Obstruction order:", len(core), "cuts modulo complement:", 1 << (len(core)-1))
else:
    print("First P6-free shore:", ["".join(map(str, V[i])) for i in sorted(shore)])
```
