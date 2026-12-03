```python
from itertools import combinations, permutations
from collections import Counter
from math import comb

# A graph is a 15-bit integer; bit 0 is edge (0,1), then lexicographic order.
edges = list(combinations(range(6), 2))
idx = {e: i for i, e in enumerate(edges)}
actions = [
    [1 << idx[tuple(sorted((p[u], p[v])))] for u, v in edges]
    for p in permutations(range(6))
]

def orbits(k):
    owner, copies = {}, []
    for g in range(1 << 15):
        if g.bit_count() != k or g in owner:
            continue
        bits = [i for i in range(15) if g >> i & 1]
        orbit = sorted({sum(a[i] for i in bits) for a in actions})
        assert orbit[0] == g and not any(x in owner for x in orbit)
        owner.update(dict.fromkeys(orbit, len(copies)))
        copies.append(orbit)
    assert len(copies) == 24 and len(owner) == comb(15, k)
    return owner, copies

lo_id, lo = orbits(7)
_, hi = orbits(8)
orbs = lo + hi
weights = list(map(len, orbs))
probes = [o[0] for o in lo]

def deletions(g):
    return [g ^ (1 << i) for i in range(15) if g >> i & 1]

shadow = []
for orbit in hi:
    ids = {lo_id[x] for x in deletions(orbit[0])}
    assert ids == {lo_id[x] for g in orbit for x in deletions(g)}
    shadow.append(sum(1 << i for i in ids))

# Each probe has a 128-bit trace mask followed by a zero guard bit.
packed = [0] * 48
for s, probe in enumerate(probes):
    bits = [1 << i for i in range(15) if probe >> i & 1]
    sub = [0]
    for b in bits:
        sub += [x | b for x in sub]
    tracebit = {x: 1 << j for j, x in enumerate(sub)}
    for t, orbit in enumerate(orbs):
        mask = 0
        for g in orbit:
            mask |= tracebit[g & probe]
        packed[t] |= mask << (129 * s)

ones = sum(1 << (129 * s) for s in range(24))
guards = ones << 128
def shattered_count(mask):
    return ((mask + ones) & guards).bit_count()

# Three byte lookups assemble the union of any set of lower types.
lut = []
for start in (0, 8, 16):
    table = [0] * 256
    for m in range(1, 256):
        b = m & -m
        table[m] = table[m ^ b] | packed[start + b.bit_length() - 1]
    lut.append(table)

def lower_union(m):
    return lut[0][m & 255] | lut[1][(m >> 8) & 255] | lut[2][m >> 16]

all_lo = (1 << 24) - 1
assert shattered_count(lower_union(all_lo)) == 24
threshold = comb(15, 6) + 1
tested, eligible, hist = Counter(), Counter(), Counter()
group_min = {}
best = None

for h in (1, 2, 3):
    for H in combinations(range(24), h):
        allowed, upper_mask = all_lo, 0
        for t in H:
            allowed &= ~shadow[t]
            upper_mask |= packed[24 + t]
        L = [i for i in range(24) if allowed >> i & 1]
        base = sum(weights[i] for i in L) + sum(weights[24 + t] for t in H)
        for r in (0, 1, 2):
            key = h, r
            tested[key] += comb(len(L), r)
            if base < threshold:
                continue
            for D in combinations(L, r):
                size = base - sum(weights[i] for i in D)
                if size < threshold:
                    continue
                keep = allowed ^ sum(1 << i for i in D)
                score = shattered_count(upper_mask | lower_union(keep))
                eligible[key] += 1
                hist[score] += 1
                group_min[key] = min(group_min.get(key, 25), score)
                candidate = (score, -size, H, D, keep)
                if best is None or candidate < best:
                    best = candidate

print("size threshold:", threshold)
print("(upper types, extra omissions): generated, size-qualified, min shattered types")
for key in sorted(tested):
    print(key, tested[key], eligible[key], group_min.get(key))
print("total generated / qualified:", sum(tested.values()), sum(eligible.values()))
print("shattered-type count -> number of qualified families:", sorted(hist.items()))
assert best is not None
score, neg_size, H, D, keep = best
L = [i for i in range(24) if keep >> i & 1]
print("minimizer; size:", -neg_size)
print("upper (representative, orbit size):", [(hi[i][0], len(hi[i])) for i in H])
print("lower (representative, orbit size):", [(lo[i][0], len(lo[i])) for i in L])
print("optional omissions (representatives):", [lo[i][0] for i in D])

# Independent check of the minimizer with ordinary sets of labeled graphs.
A = {g for i in L for g in lo[i]}
B = {g for i in H for g in hi[i]}
assert not any(x in A for g in B for x in deletions(g))
F = A | B
assert len(F) == -neg_size
direct = []
for s in probes:
    traces = {g & s for g in F}
    missing = min((x for x in range(s + 1) if x & s == x and x not in traces),
                  default=None)
    direct.append((s, len(traces), missing))
assert sum(n == 128 for _, n, _ in direct) == score
print("(probe representative, trace count, first missing 15-bit mask):", direct)
```
