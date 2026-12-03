```python
from itertools import combinations, product
from functools import reduce
from operator import or_
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

FULL = (1 << 32) - 1
ROWS = (0, 1, 2, 4, 5)

def subsets(mask):
    h = mask
    while True:
        yield h
        if not h:
            return
        h = (h - 1) & mask

def blocks(d):
    return [((d << s) & FULL) | (d >> (32 - s)) for s in range(32)]

def row_choices(r, opposite):
    step = 2 if opposite else 1
    return [(1 << (r + 8*h)) | (1 << (r + 8*((h + step) % 4)))
            for h in range(2 if opposite else 4)]

def points(mask):
    return tuple(i for i in range(32) if mask & (1 << i))

def reservoir(d, b, t):
    return {h for a, c in combinations(t, 2)
            for h in subsets(b[a] & b[c]) if h & ~d}

ranked = []
private_counts = {}
discarded = 0
for opp in combinations(ROWS, 2):
    for parts in product(*(row_choices(r, r in opp) for r in ROWS)):
        d = sum(parts)
        assert d.bit_count() == 10 and d not in private_counts
        b = blocks(d)
        private = 1024 - len({k for v in b[1:] for k in subsets(d & v)})
        private_counts[d] = private
        six = sorted(sorted(range(1, 32),
                            key=lambda s: (-(d & b[s]).bit_count(), s))[:6])
        pairs = {(a, c): {h for h in subsets(b[a] & b[c]) if h & ~d}
                 for a, c in combinations(six, 2)}
        for a, c, e in combinations(six, 3):
            o = pairs[a, c] | pairs[a, e] | pairs[c, e]
            support = reduce(or_, o, 0)
            if any((support & ~v) == 0 for v in b):
                discarded += 1
                continue
            ranked.append((-len(o), d, (a, c, e), private))

assert len(private_counts) == 2560 and discarded + len(ranked) == 51200
ranked.sort()  # Ties in |O|: increasing D bitmask, then lexicographic T.
sizes = Counter(-neg for neg, d, t, p in ranked)
print("shapes, triples, discarded common-placement, retained:",
      len(private_counts), 51200, discarded, len(ranked))
print("largest retained |O| values and multiplicities:", sorted(sizes.items(), reverse=True)[:5])
print("private star holes, min/max over shapes:", min(private_counts.values()), max(private_counts.values()))
print("retained reservoirs certified by private holes alone:",
      sum(p >= -neg for neg, d, t, p in ranked))
if ranked:
    slack, d, t, p, k = min((p + neg, d, t, p, -neg) for neg, d, t, p in ranked)
    print("minimum private-|O|:", slack, "at D,T,private,|O|:", points(d), t, p, k)

for neg, d, t, private in ranked[:16]:
    b = blocks(d)
    o = sorted(reservoir(d, b, t))
    star = sorted(subsets(d))
    def placements(h):
        return sum(1 << s for s, v in enumerate(b) if not (h & ~v))
    left = np.array([placements(h) for h in o], dtype=np.uint32)
    right = np.array([placements(h) for h in star], dtype=np.uint32)
    assert len(o) == -neg and len(star) == 1024 and int((right == 1).sum()) == private
    assert np.bitwise_and.reduce(left) == 0
    assert ((left[:, None] & left[None, :]) != 0).all()
    bad = (left[:, None] & right[None, :]) == 0
    mate = maximum_bipartite_matching(csr_matrix(bad), perm_type="column")
    assert len(mate) == len(o)
    matched = np.flatnonzero(mate >= 0)
    m = len(matched)
    assert len(set(mate[matched])) == m and bad[matched, mate[matched]].all()
    print(f"D=0x{d:08x} T={t} |O|={len(o)} private={private} m={m} best={1024+len(o)-m}")
    if m < len(o):
        x = set(np.flatnonzero(mate < 0).tolist())
        while True:
            neighbors = bad[sorted(x)].any(axis=0)
            more = {i for i in matched if neighbors[mate[i]]}
            if more <= x:
                break
            x.update(more)
        keep = np.flatnonzero(~neighbors)
        assert len(x) - int(neighbors.sum()) == len(o) - m
        family = np.concatenate((left[sorted(x)], right[keep]))
        assert len(family) > 1024 and ((family[:, None] & family[None, :]) != 0).all()
        def index_mask(indices):
            return hex(sum(1 << int(i) for i in indices))
        print("COUNTEREXAMPLE: n=32, B=complement of D =", points(FULL ^ d))
        print("X index mask in numerically sorted O:", index_mask(x))
        print("retained star index mask in numerically sorted subsets of D:", index_mask(keep))
        print("|X|, |N(X)|, family size:", len(x), int(neighbors.sum()), len(family))
```
