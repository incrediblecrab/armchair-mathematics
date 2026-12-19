```python
from itertools import permutations, product
from collections import Counter
import numpy as np

V = list(permutations(range(1, 5), 3))
U = (1, 2, 3)

def hubs(j, v):
    return {U[j//2], v[((j-1)//2) % 3]}

def mul(a, b):
    return np.minimum(a @ b, 1)  # Maximum inner sum is 16.

def step(j, junction):
    m = np.zeros((24, 16, 16), dtype=np.uint8)
    for k, v in enumerate(V):
        h = hubs(j, v)
        seen = (h | hubs((j-1) % 6, v) if junction
                else {U[0]} if j == 0 else h)
        for a, b, c in product(range(1, 5), repeat=3):
            # Demand rainbow corners even if this edge's guards are omitted.
            if j and (b == c or b in h or c in h):
                continue
            # Demand the actual unguarded open-neighborhood bound even
            # if guards are present. A positive result survives every mask.
            if len(seen | {a, c}) >= 3:
                m[k, 4*(a-1)+b-1, 4*(b-1)+c-1] = 1
    return m

def classes(j):
    J, D = step(j, True), step(j, False)
    first = 2 if j == 0 else 1
    M = mul(J, D) if first == 2 else J
    found, mats = {}, {}
    n = first
    while M.tobytes() not in found:
        assert n < 128, "No short recurrence found"
        found[M.tobytes()] = n
        mats[n] = M
        M = mul(M, D)  # J D^(n-1), with the junction tested separately
        n += 1
    start = found[M.tobytes()]
    print(f"P{j}: representatives {first}..{n-1}; "
          f"first repeat {n}={start}, period {n-start}")
    return mats

C = [classes(j) for j in range(6)]

def triples(start):
    for ns in product(*(C[j] for j in range(start, start+3))):
        a, b, c = (C[start+i][n] for i, n in enumerate(ns))
        yield ns, mul(mul(a, b), c)

def pack(m):
    return np.packbits(m.reshape(24, 256), axis=-1).copy().view(np.uint64)

right = list(triples(3))
right_bits = np.stack([pack(b.transpose(0, 2, 1)) for _, b in right])
hist, per_slit = Counter(), {}
palette_hits = np.zeros(24, dtype=np.int64)
least, worst, zeros = 25, None, []
for ns, a in triples(0):
    # trace(A B)>0 iff A and transpose(B) have a common 1.
    feasible = np.any(right_bits & pack(a), axis=-1)
    counts = feasible.sum(axis=1)
    h = Counter(map(int, counts))
    hist.update(h)
    per_slit.setdefault(ns[0], Counter()).update(h)
    palette_hits += feasible.sum(axis=0)
    i = int(counts.argmin())
    if counts[i] < least:
        least = int(counts[i])
        diag = np.trace(mul(a, right[i][1]), axis1=1, axis2=2)
        assert np.array_equal(diag > 0, feasible[i])
        worst = (ns + right[i][0], diag.tolist())
    if len(zeros) < 8:
        zeros.extend(ns + right[i][0] for i in np.flatnonzero(counts == 0)[:8-len(zeros)])

print("Number of joint length classes:", sum(hist.values()))
print("Feasible palettes -> joint classes:", sorted(hist.items()))
print("Minimum by slit length representative:", {s:min(h) for s,h in per_slit.items()})
print("Least feasible palettes:", least, "lengths and 24 Boolean diagonal counts:", worst)
print("Joint classes surviving per V (lexicographic):", palette_hits.tolist())
print("First all-zero robust classes (not counterexamples by themselves):", zeros)
```
