```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import comb, prod
import numpy as np

V = [v for v in product(range(2), repeat=4) if sum(v) >= 2]
supports = [s for s in combinations(V, 5) if max(map(sum, s)) >= 3]
H = np.array(list(product(range(9), repeat=5)), dtype=np.int16)
ALL = (1 << len(H)) - 1

@lru_cache(None)
def lifts(m, a):
    opts = [range((-x) % 9, 13, 9) for x in a]
    out = []
    for L in product(*opts):
        d = 54 - m - sum(L)
        if 0 <= d <= 8:
            lo = d + sum(max(0, l-8) for l in L)
            hi = d + sum(min(4, l) for l in L)
            out.append((L, d, lo, hi))
    return out

@lru_cache(None)
def residue_mask(m, sorted_a):
    return sum(1 << r for r in {
        n % 9 for _, _, lo, hi in lifts(m, sorted_a) for n in range(lo, hi+1)
    })

# First test a universal subprofile: all eight copies of any one cap-eight mark.
counts = {}
for v in V:
    for h in range(9):
        n = 0
        for L, d, _, _ in lifts(8, tuple(8*x for x in v)):
            for b in product(*(range(max(0,l-8), min(4,l)+1) for l in L)):
                if (d + sum(b) + 8*h) % 9 == 0:
                    n += comb(8,d) * prod(comb(8,l-u)*comb(4,u) for l,u in zip(L,b))
        key = (sum(v), h)
        assert counts.get(key, n) == n
        counts[key] = n
print("Single cap-eight fiber: indexed N54 contributions, columns h=0,...,8")
for w in (2,3,4):
    print(w, [counts[w,h] for h in range(9)])
assert min(counts.values()) > 0

# Determine the minimum mark count distribution. Through seven marks the
# 8,8,8,7,7 cap placement does not restrict any profile.
def comps(m, n):
    if n == 1:
        yield (m,)
    else:
        for i in range(m+1):
            for rest in comps(m-i, n-1):
                yield (i,)+rest

T = {m: np.array(sorted(comps(m,5), key=max, reverse=True), dtype=np.int16)
     for m in (6,7)}
@lru_cache(None)
def planes(t):
    residues = (-H @ np.array(t, dtype=np.int16)) % 9
    return tuple(int.from_bytes(np.packbits(residues == r, bitorder="little").tobytes(),
                                "little") for r in range(9))

@lru_cache(1024)
def hits(t, mask):
    return ALL if mask == 511 else sum(p for r,p in enumerate(planes(t)) if mask >> r & 1)

# With <=5 marks, every projected coordinate needs at most 9 axis
# terms (the next lift is >=13); even 5+4*9+8 is less than 54.
hist = Counter()
examples = {}
for s in supports:
    live = ALL
    for m in (6,7):
        arows = T[m] @ np.array(s, dtype=np.int16)
        for t, a in zip(T[m], arows.tolist()):
            mask = residue_mask(m, tuple(sorted(a)))
            if mask:
                live &= ~hits(tuple(t.tolist()), mask)
                if not live:
                    break
        if m == 6:
            hist[6] += len(H) - live.bit_count()
            after6 = live
        else:
            hist[7] += after6.bit_count() - live.bit_count()
            hist[8] += live.bit_count()
        if live and m not in examples:
            examples[m] = (s, tuple(H[(live & -live).bit_length()-1].tolist()))
assert sum(hist.values()) == len(supports)*9**5
print("Supports:",len(supports), "cap placements per support:",comb(5,2))
print("Minimum marks -> number of sequences including cap placements:",
      {m:10*hist[m] for m in (6,7,8)})
print("First support and heights surviving through m marks:",examples)
```
