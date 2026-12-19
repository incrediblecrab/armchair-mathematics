```python
from itertools import combinations, permutations, product
from math import comb, prod
from collections import Counter
import numpy as np

# Types: A, B, P, Q, L0,L1,L2, R0,R1,R2.
# The seven-sides are X=P+L and Y=Q+R. A bit of m denotes an H-edge.
cap = (3, 3, 4, 4, 1, 1, 1, 1, 1, 1)
stride = (64, 256, 1024, 5120, 1, 2, 4, 8, 16, 32)
pairs = list(combinations(range(6), 2))
bit = {e: 1 << t for t, e in enumerate(pairs)}
stars = [sum(b for e, b in bit.items() if v in e) for v in range(6)]
valid = [m for m in range(1 << 15) if all(m & s != s for s in stars)]

# Enumerate labeled completions, sharing computations only for actual
# relabelings within L and within R. No symmetry is required of a completion.
actions = []
for l in permutations(range(3)):
    for r in permutations(range(3, 6)):
        perm = l + r
        actions.append([bit[tuple(sorted((perm[i], perm[j])))] for i, j in pairs])
seen, reps, weights = set(), [], []
for m in valid:
    if m in seen:
        continue
    bits = [t for t in range(15) if m >> t & 1]
    orbit = {sum(a[t] for t in bits) for a in actions}
    reps.append(m)
    weights.append(len(orbit))
    seen.update(orbit)
assert seen == set(valid) and sum(weights) == len(valid)
masks = np.array(reps, dtype=np.int32)
weights = np.array(weights, dtype=np.int64)
print("raw masks, degree-admissible labeled masks, representatives:",
      1 << 15, len(valid), len(reps), flush=True)

frozen_H = {(0, 2), (1, 3), (2, 3)}
frozen_H.update((0, i) for i in range(4, 7))
frozen_H.update((1, i) for i in range(7, 10))
edge = {}
for i in range(10):
    for j in range(i, 10):
        if i >= 4 and i < j:
            edge[i, j] = (masks & bit[i - 4, j - 4]) == 0
        else:
            edge[i, j] = np.full(len(reps), (i, j) not in frozen_H and
                                 (i != j or cap[i] >= 2), dtype=bool)

def encode(c):
    return sum(a * b for a, b in zip(c, stride))

states = sorted((encode(c), c) for c in product(*(range(v + 1) for v in cap))
                if sum(c) <= 10 and sum(c) % 2 == 0)
idx = {s: t for t, (s, c) in enumerate(states)}
full = encode(cap)
# Even on ten vertices there are at most 9!! = 945 perfect matchings.
p = np.zeros((len(states), len(reps)), dtype=np.int16)
p[0] = 1
for t, (s, c) in enumerate(states[1:], 1):
    i = next(i for i, n in enumerate(c) if n)
    for j in range(i, 10):
        choices = c[j] - (i == j)
        if choices and edge[i, j].any():
            p[t] += choices * p[idx[s - stride[i] - stride[j]]] * edge[i, j]

half = [(s, c) for s, c in states if sum(c) == 10]
hr = np.array([idx[s] for s, c in half])
cr = np.array([idx[full - s] for s, c in half])
mult = np.array([prod(comb(a, b) for a, b in zip(cap, c)) for s, c in half],
                dtype=np.int64)
assert mult.sum() == comb(20, 10) and np.array_equal(hr[::-1], cr)
bad = p[hr] == 0
closed = ~(bad != bad[::-1]).any(axis=0)
assert (~bad).any(axis=0).all()  # A 5-matching exists in every completion.
ci = np.flatnonzero(closed)
w = weights[ci]
print("half occupancies, labeled halves:", len(half), int(mult.sum()))
print("closure passes (representatives, labeled), labeled failures:",
      len(ci), int(w.sum()), int(weights[~closed].sum()))

def hist(values, multiplicities):
    h = Counter()
    for v, n in zip(values, multiplicities):
        h[int(v)] += int(n)
    return dict(sorted(h.items()))

print("unmatchable labeled halves -> labeled closure passes:",
      hist(mult @ bad[:, ci], w), flush=True)

if len(ci):
    pc = np.ascontiguousarray(p[:, ci])
    del p
    essential = np.zeros(len(ci), dtype=int)
    total = np.zeros(len(ci), dtype=int)
    witnesses = {}
    for (i, j), present in edge.items():
        present = present[ci]
        if not present.any():
            continue
        rows = [t for t, (s, c) in enumerate(half)
                if c[i] >= 1 and c[j] >= 1 + (i == j)]
        restrows = [idx[half[t][0] - stride[i] - stride[j]] for t in rows]
        whole, rest, exterior = pc[hr[rows]], pc[restrows], pc[cr[rows]]
        eligible = (rest > 0) & (exterior > 0)
        forced = eligible & (whole == rest) & present
        critical = forced.any(axis=0)
        copies = comb(cap[i], 2) if i == j else cap[i] * cap[j]
        total += copies * present
        essential += copies * critical
        witnesses[i, j] = (rows, forced.argmax(axis=0), critical)
        if (i, j) == (0, 3):
            # Multiplicity with one PARTICULAR a in A and q in Q included.
            mu = np.array([prod(comb(cap[v] - (v in (i, j)),
                                     half[t][1][v] - (v in (i, j)))
                                for v in range(10)) for t in rows], dtype=np.int64)
            assert mu.sum() == comb(18, 8)
            gaps = np.where(eligible, whole - rest, 1000)
            minima = gaps.min(axis=0)
            print("fixed aq: eligible labeled (graph,half) pairs, forced pairs:",
                  int((mu @ eligible) @ w), int((mu @ forced) @ w))
            print("fixed aq: minimum surviving matchings -> labeled graphs "
                  "(1000 means no eligible half):", hist(minima, w))
            if eligible.any():
                t, g = np.unravel_index(gaps.argmin(), gaps.shape)
                print("attained aq minimum: free H mask, occupancy, "
                      "p(S), p(S-a-q), p(V-S):",
                      reps[ci[g]], half[rows[t]][1], int(whole[t, g]),
                      int(rest[t, g]), int(exterior[t, g]))

    assert np.array_equal(total, [132 - reps[g].bit_count() for g in ci])
    print("dispensable labeled G-edges -> labeled closure passes:",
          hist(total - essential, w))
    survivors = np.flatnonzero(total == essential)
    print("minimal survivors (representatives, labeled):",
          len(survivors), int(w[survivors].sum()))
    if len(survivors):
        g = survivors[0]
        m = reps[ci[g]]
        print("candidate H: frozen joins A-X, B-Y, P-Q; additional free edges",
              [e for e in pairs if m & bit[e]])
        print("candidate closure table (p(S)>0,p(V-S)>0) -> labeled halves:",
              {(a, b): int(mult[((pc[hr, g] > 0) == a) &
                                ((pc[cr, g] > 0) == b)].sum())
               for a, b in product((False, True), repeat=2)})
        for (i, j), (rows, first, critical) in witnesses.items():
            if critical[g]:
                t = rows[first[g]]
                s, c = half[t]
                print("edge types, witness occupancy, p(S), p(S-u-v), p(V-S):",
                      (i, j), c, int(pc[hr[t], g]),
                      int(pc[idx[s - stride[i] - stride[j]], g]), int(pc[cr[t], g]))
else:
    print("minimal survivors: 0")
```
