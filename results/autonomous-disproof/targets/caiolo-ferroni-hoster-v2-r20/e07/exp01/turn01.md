```python
from itertools import combinations, combinations_with_replacement, permutations, accumulate
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

# Bit u-1 of each layer mask denotes the vector u, with u=1,...,7.
def pack(t):
    a, b, c = t
    return a | (b << 7) | (c << 14)

span3 = [1] * 128
for m in range(1, 128):
    bit = m & -m
    v = bit.bit_length()
    s = span3[m ^ bit]
    span3[m] = s | sum(1 << (u ^ v) for u in range(8) if (s >> u) & 1)
sp = np.array(span3, dtype=np.uint8)
dim = np.array([s.bit_count().bit_length() - 1 for s in range(256)], dtype=np.int8)
d = dim[sp]
rank = (d[:, None, None] + d[None, :, None] + d[None, None, :]
        - dim[sp[:, None, None] & sp[None, :, None] & sp[None, None, :]]).ravel()

gl = []
for i, j, k in permutations(range(1, 8), 3):
    if i ^ j == k:
        continue
    f = [0, i, j, i ^ j, k, i ^ k, j ^ k, i ^ j ^ k]
    g = [0] * 128
    for m in range(1, 128):
        bit = m & -m
        g[m] = g[m ^ bit] | (1 << (f[bit.bit_length()] - 1))
    gl.append(g)
assert len(gl) == 168

seen, reps = set(), []
orbit_counts, labeled_counts = Counter(), Counter()
for t in combinations_with_replacement(range(128), 3):
    if t in seen:
        continue
    a, b, c = t
    orb = {tuple(sorted((g[a], g[b], g[c]))) for g in gl}
    assert not seen.intersection(orb)
    seen.update(orb)
    w = len(orb) * (1 if a == c else 3 if a == b or b == c else 6)
    r = int(rank[pack(t)])
    orbit_counts[r] += 1
    labeled_counts[r] += w
    if r == 6:
        reps.append((t, w))
assert len(seen) == comb(130, 3)
assert [labeled_counts[r] for r in range(7)] == np.bincount(rank).tolist()
print("orbits by rank:", sorted(orbit_counts.items()))
print("labeled subsets by rank:", sorted(labeled_counts.items()), flush=True)

cols = list(range(1, 8)) + [u << 3 for u in range(1, 8)] + [9*u for u in range(1, 8)]
levels, ambient_counts = [], []
for r in range(7):
    traces, count = [], 0
    for piv in combinations(range(6), r):
        free = [(i, j) for i, p in enumerate(piv)
                for j in range(p + 1, 6) if j not in piv]
        for code in range(1 << len(free)):
            rows = [1 << p for p in piv]
            for k, (i, j) in enumerate(free):
                if (code >> k) & 1:
                    rows[i] |= 1 << j
            vectors = [0]
            for v in rows:
                vectors += [v ^ u for u in vectors]
            space = sum(1 << u for u in vectors)
            tr = sum(1 << j for j, v in enumerate(cols) if (space >> v) & 1)
            count += 1
            if rank[tr] == r:
                traces.append(tr)
    assert len(traces) == len(set(traces))
    levels.append(np.array(traces, dtype=np.int32))
    ambient_counts.append(count)
assert ambient_counts == [1, 63, 651, 1395, 651, 63, 1]
print("full-configuration flat counts:", list(map(len, levels)), flush=True)

inc = {}
for i, j in combinations(range(7), 2):
    lo, hi = levels[i][:, None], levels[j][None, :]
    inc[i, j] = csr_matrix(((lo & hi) == lo).astype(np.int64))

# Triangular solve L H = Z, using the column ending at the top.
# Every inverse-chain term has coefficient 1-norm <= 2^6, and the ambient
# lattice has only 615195 maximal flags, each with <= 2^5 interior subflags.
data = []
for start in range(0, len(reps), 64):
    batch = reps[start:start+64]
    masks = np.array([pack(t) for t, w in batch], dtype=np.int32)
    B = len(batch)
    H = {}
    for i in reversed(range(7)):
        gap = 6 - i
        p = np.zeros((len(levels[i]), gap + 1, B), dtype=np.int64)
        p[:, gap, :] = (-1)**gap
        for j in range(i + 1, 7):
            q = (inc[i, j] @ H[j].reshape(len(levels[j]), -1)).reshape(len(levels[i]), 7-j, B)
            sign = (-1)**(j-i)
            for k in range(j-i+1):
                p[:, k:k+7-j, :] -= sign*q
        active = rank[levels[i][:, None] & masks[None, :]] == i
        H[i] = p * active[:, None, :]
    for (t, w), h in zip(batch, H[0][0].T.tolist()):
        assert h[6] == 0 and h[:6] == h[:6][::-1]
        a = h[0]
        b = h[1] - 5*a
        c = h[2] - 10*a - 3*b
        data.append((t, w, a, b, c))

def ratio(row):
    _, _, a, b, c = row
    return Fraction(b*b, 4*a*c)

eligible = [row for row in data if row[2] > 0 and row[4] > 0]
best = min(map(ratio, eligible))
ties = [row for row in eligible if ratio(row) == best]
bad = [row for row in data if row[3]**2 < 4*row[2]*row[4]]
print("distinct gamma triples:", len({row[2:] for row in data}))
print("coefficient minima:", [min(row[i] for row in data) for i in (2, 3, 4)])
print("minimum discriminant:", min(b*b-4*a*c for _, _, a, b, c in data))
print("negative discriminants (orbits, labeled subsets):", len(bad), sum(row[1] for row in bad))
print("minimum R:", best, "minimizing (masks, orbit_size, a, b, c):", ties)
print("size : number of rank-six orbits, minimum R")
for n in range(6, 22):
    group = [row for row in eligible if pack(row[0]).bit_count() == n]
    if group:
        print(n, len(group), min(map(ratio, group)))
for q in range(1, 33):
    for p in range(1, q+1):
        mx = max(q*q*a-p*q*b+p*p*c for _, _, a, b, c in data)
        if mx < 0:
            print("common separator z, maximum q^2 G(z):", Fraction(-p, q), mx)
            break
    else:
        continue
    break

# Independent defining-kernel check: generate spans directly from retained
# columns, then compute every interval Mobius number and reduced kernel.
def direct(t):
    spaces = {1}
    for j, v in enumerate(cols):
        if not (pack(t) >> j) & 1:
            continue
        extra = set()
        for u in spaces:
            if (u >> v) & 1:
                continue
            s, enlarged = u, u
            while s:
                bit = s & -s
                enlarged |= 1 << ((bit.bit_length()-1) ^ v)
                s ^= bit
            extra.add(enlarged)
        spaces.update(extra)
    flats = sorted(spaces, key=lambda u: (u.bit_count(), u))
    rks = [u.bit_count().bit_length()-1 for u in flats]
    mu, h = [{0: 1}], [[1]]
    for j in range(1, len(flats)):
        sums = {}
        for v in range(j):
            if flats[v] & flats[j] != flats[v]:
                continue
            for i, m in mu[v].items():
                if i not in sums:
                    sums[i] = [0]*(rks[j]-rks[i])
                sums[i][rks[v]-rks[i]] += m
        muj, hj = {j: 1}, [0]*rks[j]
        for i, row in sums.items():
            muj[i] = -sum(row)
            sign = (-1)**(len(row)+1)
            for k, partial in enumerate(accumulate(row)):
                for e, val in enumerate(h[i]):
                    hj[k+e] += sign*partial*val
        mu.append(muj)
        h.append(hj)
    return [rks.count(i) for i in range(7)], h[-1]

checks = {ties[0][0], (127, 127, 127)}
if bad:
    checks.add(bad[0][0])
for t, w, a, b, c in data:
    if t in checks:
        f, h = direct(t)
        expected = [a, 5*a+b, 10*a+3*b+c]
        assert h == expected + expected[::-1]
        print("defining inversion: masks, flats by rank, H ascending, gamma, discriminant:",
              t, f, h, (a, b, c), b*b-4*a*c, flush=True)
```
