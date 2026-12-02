```python
from collections import Counter
from functools import cache
from itertools import combinations, groupby, permutations
from math import comb, factorial
import numpy as np

def cycle_edges(c):
    return [tuple(sorted((a, b))) for a, b in zip(c, c[1:] + c[:1])]

def longest_at_all_cuts(x):
    # Each row is a circle of 28 endpoint masks; columns are interval starts.
    s = np.arange(28)
    nxt = (s + 1) % 28
    low = high = free = np.ones_like(x)
    for gap in range(1, 28):
        blue = (x & x[:, (s + gap) % 28]) != 0
        # low/high force the first traversal vertex to be the low/high endpoint.
        # Either skip the opposite endpoint, or take it and switch sides.
        old_low, old_high = low, high[:, nxt]
        low = np.maximum(old_low, blue * (1 + old_high))
        high = np.maximum(old_high, blue * (1 + old_low))
        free = np.maximum(free[:, nxt], low)
    return free

def verify(word, expected):
    w = tuple(sum(1 << (v-1) for v in edge) for edge in word)
    red4 = sum(1 for a,b,c,d in combinations(w, 4)
               if not ((a & b) or (b & c) or (c & d) or (d & a)))
    blue9 = sum(1 for a,b,c,d,e,f,g,h,i in combinations(w, 9)
                if (a & i) and (i & b) and (b & h) and (h & c)
                and (c & g) and (g & d) and (d & f) and (f & e))
    # Independently reconstruct a longest traversal by trying each next vertex.
    @cache
    def path(lo, hi, at_high):
        first = hi if at_high else lo
        candidates = ((first,) + path(lo, j, False)
                      for j in ())  # replaced below by the appropriate side
        if at_high:
            candidates = ((first,) + path(j, hi-1, False)
                          for j in range(lo, hi) if w[first] & w[j])
        else:
            candidates = ((first,) + path(lo+1, j, True)
                          for j in range(lo+1, hi+1) if w[first] & w[j])
        return max(candidates, key=len, default=(first,))
    witness = max((path(i, 27, False) for i in range(28)), key=len)
    ordered = sorted(witness)
    assert list(witness) == [ordered[t//2 if t%2 == 0 else -1-t//2]
                             for t in range(len(ordered))]
    assert len(witness) == expected and red4 == 0 and (blue9 == 0) == (expected < 9)
    print("linear edge-copy order (type, run length):",
          [(f"{a}{b}", sum(1 for _ in g)) for (a,b),g in groupby(word)])
    print("direct subset counts: red MC4", red4, "/", comb(28,4),
          "; blue AP9", blue9, "/", comb(28,9))
    print("longest blue traversal (1-based):", tuple(i+1 for i in witness))

base = (1,2,3,4,5,6,7)
orders = np.array([(0,) + p for p in permutations(range(1,9))], dtype=np.uint8)
assert len(orders) == factorial(8)

for extra in [(1,3,2,4,5,6,7), (1,4,3,2,5,6,7)]:
    mult = Counter(cycle_edges(base)*3 + cycle_edges(extra))
    types = sorted(mult)
    assert len(types) == 9 and sum(mult.values()) == 28
    masks = np.array([(1 << (a-1)) | (1 << (b-1)) for a,b in types], dtype=np.uint8)
    sizes = np.array([mult[e] for e in types], dtype=int)
    t = masks[orders].T.copy()
    rc = np.zeros(len(orders), dtype=np.uint8)
    for i,j,k,l in combinations(range(9), 4):
        rc += ((t[i]&t[j]) | (t[j]&t[k]) | (t[k]&t[l]) | (t[l]&t[i])) == 0
    valid = orders[rc == 0]
    print("extra cycle", extra, "cyclic orders", len(orders), "red-valid", len(valid),
          "minimum red type cycles", int(rc.min()), flush=True)
    if not len(valid):
        continue
    boundary, split = Counter(), Counter()
    best, example = 29, None
    for start in range(0, len(valid), 256):
        batch = valid[start:start+256]
        ids = np.stack([np.repeat(p, sizes[p]) for p in batch])
        lengths = longest_at_all_cuts(masks[ids])
        at_boundary = ids != np.roll(ids, 1, axis=1)
        for hist, values in ((boundary, lengths[at_boundary]), (split, lengths[~at_boundary])):
            hist.update({i:int(n) for i,n in enumerate(np.bincount(values)) if n})
        r, cut = np.unravel_index(lengths.argmin(), lengths.shape)
        if int(lengths[r,cut]) < best:
            best = int(lengths[r,cut])
            example = [types[i] for i in np.roll(ids[r], -int(cut))]
    assert sum(boundary.values()) == 9*len(valid) and sum(split.values()) == 19*len(valid)
    print("longest blue AP in vertices -> cut count")
    print("packet-boundary:", sorted(boundary.items()), "split-packet:", sorted(split.items()))
    print("minimum", best, "over", len(valid)*28, "red-valid linear cuts")
    verify(example, best)
```
