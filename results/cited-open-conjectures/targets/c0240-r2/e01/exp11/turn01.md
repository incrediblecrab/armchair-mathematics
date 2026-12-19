```python
from random import Random
from collections import Counter

D = (0, 1, 3)
plus = [tuple((s + d) % 7 for d in D) for s in range(7)]
minus = [tuple((s - d) % 7 for d in D) for s in range(7)]
lines = [sum(1 << i for i in t) for t in plus + minus]
patterns = [h for h in range(1, 128) if any(h & ~t == 0 for t in lines)]
print("live nonempty row masks by size:", sorted(Counter(h.bit_count() for h in patterns).items()))
assert len(patterns) == 42

# A coloring bounds the whole weighted profile graph without listing its edges:
# if all columns outside each translate are independent, two distinct sets of
# the same XOR color cannot both contain that translate.
def rank(cols):
    pivots = {}
    for x in cols:
        while x:
            k = x.bit_length() - 1
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)

# Multiply each consecutive pair of bits by w in F4, where w^2 = w + 1.
def omega(x):
    a, b = x & 21, (x >> 1) & 21
    return b | ((a ^ b) << 1)

# Column (r,i,z) = e_(i,z) plus six extra bits w^r W[i].
# Eliminate the omitted whole row r+2. The six remaining columns then
# have extra bits w W[s+D], W[s-D], up to a common invertible factor w^r.
rng = Random(21)
best = -1
for trial in range(1, 250001):
    W = tuple(rng.randrange(1, 64) for _ in range(7))
    ranks = tuple(rank([omega(W[i]) for i in p] + [W[i] for i in q])
                  for p, q in zip(plus, minus))
    score = ranks.count(6)
    if score > best:
        best = score
        record = (trial, W, ranks)
    if score == 7:
        break
print("best (trial, W in coordinate order 0..6, seven ranks):", record, flush=True)

if best == 7:
    for m in (1, 2, 4, 5, 8, 11):
        k = 7*m + 6
        extra = (W, tuple(map(omega, W)), tuple(omega(omega(x)) for x in W))
        def col(r, i, z):
            return (1 << (7*z+i)) | (extra[r][i] << (7*m))
        hist = Counter()
        for r in range(3):
            omitted = [col((r+2)%3, i, z) for z in range(m) for i in range(7)]
            for s in range(7):
                for z in range(m):
                    outside = (omitted + [col(r, i, z) for i in plus[s]]
                               + [col((r+1)%3, i, z) for i in minus[s]])
                    assert len(outside) == k
                    hist[rank(outside)] += 1
        assert hist == {k: 21*m}
        # The fixed-translate family is a union of whole profiles: each of
        # its two constrained rows has eight choices, all at marked slice 0.
        dead = (1 << (7*m)) - 1 - len(patterns)*m
        fixed_weight = 8*8*(1 + len(patterns) + (m-1)*len(patterns) + dead)
        assert fixed_weight == 1 << k
        print("m, complement-rank histogram, attained weight, color bound:",
              m, dict(hist), fixed_weight, 1 << k)
```
