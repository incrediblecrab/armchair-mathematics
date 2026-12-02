```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import defaultdict, Counter
from math import comb
import numpy as np

q = 9
V = tuple(range(1, 16))
bits = {v: tuple((v >> j) & 1 for j in range(4)) for v in V}
def vsum(T):
    return tuple(sum(bits[v][j] for v in T) for j in range(4))

# A short certificate works for every q >= 9: use q-1 copies of
# four heavy vertices A and four terms B disjoint from A, with sum B = sum A.
by_sum = defaultdict(list)
for B in combinations_with_replacement(V, 4):
    by_sum[vsum(B)].append(B)
trades = {}
for A in combinations(V, 4):
    trades[A] = [B for B in by_sum[vsum(A)] if not set(A).intersection(B)]

perms = [{v: sum(bits[v][j] << p[j] for j in range(4)) for v in V}
         for p in permutations(range(4))]
seen = set()
stats = Counter()
examples = {}
for H in combinations(V, 8):
    if H in seen:
        continue
    orbit = {tuple(sorted(p[v] for v in H)) for p in perms}
    seen.update(orbit)
    w = len(orbit)
    U = tuple(v for v in V if v not in H)
    Eall = set(combinations_with_replacement(U, 4))
    needs = {tuple(v for v in B if v not in H)
             for A in combinations(H, 4) for B in trades[A]}
    stats["heavy supports"] += w
    if () in needs:
        stats["base-only short trade: supports"] += w
        stats["universal short trade: candidates"] += w * len(Eall)
        continue
    covered = {tuple(sorted(R + F)) for R in needs
               for F in combinations_with_replacement(U, 4-len(R))}
    stats["universal short trade: candidates"] += w * len(covered)
    left = Eall - covered
    if not left:
        continue

    # Exact Boolean generating function for the indexed heavy terms.
    # D[t,z] says that t selected indices have coordinate sum z modulo q.
    D = np.zeros((4*q+1,) + (q,)*4, dtype=bool)
    D[(0,)*5] = True
    for v in H:
        for i in range(q-1):
            D[1:] |= np.roll(D[:-1], bits[v], axis=(1,2,3,4))
    for E in sorted(left):
        good = False
        for r in range(5):
            for F in combinations(E, r):
                z = vsum(F)
                if D[(4*q-r,) + tuple(-a % q for a in z)]:
                    good = True
                    break
            if good:
                break
        label = "q=9 DP witness beyond short trades" if good else "q=9 certified N36=0"
        stats[label] += w
        examples.setdefault(label, (H,E))

assert len(seen) == comb(15,8)
assert (stats["universal short trade: candidates"] +
        stats["q=9 DP witness beyond short trades"] +
        stats["q=9 certified N36=0"]) == comb(15,8)*comb(10,4)
print("Restricted multiplicity vectors:", comb(15,8)*comb(10,4))
print(dict(stats))
print("First exceptional cases (heavy vertices, four extra terms):", examples)
```
