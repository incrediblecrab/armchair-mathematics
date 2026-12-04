```python
from collections import Counter
from math import comb
from random import Random

r = 17
rng = Random(17006468)
W = 120  # Each coefficient is at most 2^119, so packed counts cannot carry.
digit = (1 << W) - 1

def perm(tag, sign):
    return tuple(sum((((s >> (2*i)) + sign*((tag >> (2-i)) & 1)) & 3)
                     << (2*i) for i in range(3)) for s in range(64))

minus = [perm(t, -1) for t in range(8)]
plus = [perm(t, 1) for t in range(8)]

def layout(c):
    buckets = [[] for _ in range(r)]
    for v, n in sorted(c.items()):
        j = max(0, v.bit_length()-1)
        tag = (v << 2) >> j
        assert tag < 8 and (tag << j) == (v << 2)
        buckets[j].extend([(v, tag)] * n)
    return buckets[::-1]

def count_and_trace(buckets):
    d = [1] + [0]*63
    trace = []
    for bucket in buckets:
        rows = []
        for v, tag in bucket:
            rows.append((v, tag, d))
            d = [d[s] + (d[t] << W) for s, t in enumerate(minus[tag])]
        trace.append(rows)
        d = d[::4] + [0]*48  # Finalize this coordinate at residue zero.
    return d[0], trace

def anchor(trace, rule):
    n, s = 64, 0
    a = Counter()
    for rows in reversed(trace):
        s *= 4
        for v, tag, d in reversed(rows):
            t = minus[tag][s]
            skip = (d[s] >> (W*n)) & digit
            take = ((d[t] >> (W*(n-1))) & digit) if n else 0
            assert skip + take
            if (take and not skip) or (take and
                    (rule == 1 or (rule == 2 and rng.randrange(skip+take) < take))):
                a[v] += 1
                n, s = n-1, t
    assert (n, s) == (0, 0)
    assert all(sum(m*((v >> j) & 1) for v, m in a.items()) % 4 == 0
               for j in range(r))
    return a

def exchange_layers(buckets, a):
    # Bit 64*x+y denotes removing x indexed A terms and adding y indexed B terms.
    # Since |B|=55, the y field never overflows.
    d = [1] + [0]*63
    left = a.copy()
    for bucket in buckets:
        for v, tag in bucket:
            if left[v]:
                left[v] -= 1
                p, shift = plus[tag], 64
            else:
                p, shift = minus[tag], 1
            d = [d[s] | (d[t] << shift) for s, t in enumerate(p)]
        d = d[::4] + [0]*48
    return [x for x in range(52) if (d[0] >> (65*x + 4)) & 1]

# Use 38 distinct tripled high masks, the number giving 114 high terms.
# Ordering masks as binary integers, each high mask lies in a three-bit
# window. Keeping the five low terms explicit avoids presuming their sums.
high = [((4+h) << (j-2)) for j in range(2, r) for h in range(4)
        if ((4+h) << (j-2)) > 4]
lows = [(0,1,2,3,4), (0,0,0,1,1), (0,1,1,2,3), (1,2,3,4,4)]
assert len(high) == 59 and comb(35, 24) == 417225900
hist = [Counter() for _ in range(3)]
worst = None
smallest = None
for i in range(160):
    if i % 4 == 0:
        # Also test supports concentrated at one end or in separated runs.
        scores = {v: rng.randrange(12) + (v.bit_length() % (3+i%7))
                  for v in high}
        H = sorted(sorted(high, key=scores.get)[:38])
    else:
        H = sorted(rng.sample(high, 38))
    low = lows[i % len(lows)]
    c = Counter({v:3 for v in H}) + Counter(low)
    assert sum(c.values()) == 119
    buckets = layout(c)
    poly, trace = count_and_trace(buckets)
    n64, n68 = [(poly >> (W*L)) & digit for L in (64, 68)]
    assert n64 > 0
    if smallest is None or n68 < smallest[0]:
        smallest = n68, H, low
    for rule in range(3):
        a = anchor(trace, rule)
        ds = exchange_layers(buckets, a)
        assert bool(ds) == bool(n68)
        x = min(ds, default=52)
        hist[rule][x] += 1
        if worst is None or x > worst[0]:
            worst = x, H, low, sorted(a.items()), n64, n68, ds
print("minimum x histograms (early, late, uniformly indexed anchors):",
      [sorted(h.items()) for h in hist])
print("least unrestricted indexed N68, high masks, low terms:", smallest)
print("hardest split: x, high masks, low terms, A capacities, N64, N68, exchange layers:",
      worst)
```
