```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

# First pass: exhaust every vertex of the multiplicity polytope
# 0 <= m <= cap, sum(m) = 64 (at most one coordinate off its bounds).
E = list(combinations(range(6), 2))
cap = tuple(8 if i < 3 else 2 for i, j in E)
ext = set()
for mask in range(1 << 15):
    m = tuple(c if mask >> h & 1 else 0 for h, c in enumerate(cap))
    r = 64 - sum(m)
    if r == 0:
        ext.add(m)
    elif 0 < r < 8:
        for h, c in enumerate(cap):
            if m[h] == 0 and r < c:
                ext.add(m[:h] + (r,) + m[h+1:])

# The zero vertex is interchangeable with the two order-three vertices
# for length 36: the six degrees sum to 72, hence its degree is 0 mod 3 too.
perms = []
for p in permutations(range(3)):
    for q in permutations(range(3, 6)):
        v = p + q
        perms.append(tuple(E.index(tuple(sorted((v[i], v[j])))) for i, j in E))

dem = []
for a in product(range(0, 37, 9), repeat=3):
    for b, c in product(range(0, 37, 3), repeat=2):
        d = 72 - sum(a) - b - c
        if 0 <= d <= 36:
            dem.append(a + (b, c, d))
F = np.array(dem, dtype=np.int16)
odd = (F % 2) @ (1 << np.arange(6))
par = np.array([i.bit_count() % 2 for i in range(64)], dtype=np.int8)
cuts = [(a, b) for a in range(64) for b in range(64) if not a & b]
A, B = np.array(cuts).T
R = 63 ^ (A | B)
V = np.arange(6)
av, bv = (A[:, None] >> V) & 1, (B[:, None] >> V) & 1
lin = F @ (av - bv).T.astype(np.int16)
W = np.array([bv[:, i]*(1-av[:, j]) + bv[:, j]*(1-av[:, i])
              for i, j in E], dtype=np.int16)
inc = np.array([[int(v in e) for v in V] for e in E], dtype=np.int16)

def evaluate(m):
    x = np.array(m, dtype=np.int16)
    d = x @ inc
    ids = np.flatnonzero(np.all(F <= d, axis=1))
    adj = [0]*6
    eb = np.zeros(len(B), dtype=np.int16)
    for (i, j), n in zip(E, m):
        if n:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        if n & 1:
            eb ^= ((bv[:, j] << i) | (bv[:, i] << j)).astype(np.int16)
    parts = np.zeros((64, 6), dtype=np.int16)
    for rr in range(1, 64):
        left = rr
        k = 0
        while left:
            front = left & -left
            comp = 0
            while front:
                bit = front & -front
                comp |= bit
                front = (front ^ bit) | (adj[bit.bit_length()-1] & left & ~comp)
            parts[rr, k] = comp
            k += 1
            left ^= comp
    z = np.arange(64)[:, None] ^ eb
    tau = np.zeros((64, len(B)), dtype=np.int8)
    for col in parts.T:
        if np.any(col):
            tau += par[z & col[R]]
    offset = x @ W
    good = ids[np.all(lin[ids] + offset >= tau[odd[ids]], axis=1)]
    return len(ids), len(good), (F[good[0]].tolist() if len(good) else None)

print("edge order", E, "extreme tables", len(ext), "raw demands", len(F), flush=True)
unseen = ext.copy()
hist = Counter()
best = None
reps = 0
while unseen:
    m = unseen.pop()
    orb = {tuple(m[k] for k in p) for p in perms}
    unseen.difference_update(orb)
    m = min(orb)
    admissible, feasible, example = evaluate(m)
    hist[feasible] += len(orb)
    reps += 1
    rec = (feasible, m, admissible, example)
    if best is None or rec[:2] < best[:2]:
        best = rec
    if not feasible:
        print("COUNTEREXAMPLE", m, "bound-surviving demands", admissible, flush=True)
        break
print("orbits tested", reps, "labelled tested", sum(hist.values()),
      "zero-factor tables", hist[0], "feasible-demand range", (min(hist), max(hist)),
      "tightest (feasible count, capacities, bounded count, feasible demand)", best)
```

