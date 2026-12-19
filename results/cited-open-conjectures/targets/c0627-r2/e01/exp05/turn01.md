```python
from itertools import product
from math import prod, comb
from collections import Counter
from random import Random

def totals(q, r, u, s, m):
    choices = [range((-s*x) % q, n+1, q) for x, n in zip(u, m)]
    return (h for h in product(*choices) if sum(h) == r*q)

def interval(n, b, h):
    return max(0, h-n+b), min(b, h)

# Exhaust q=4, r=k=5. Each bit represents a complete split b.
# The two signs of 2 coincide modulo 4.
q, r = 4, 5
m = (4, 3, 7, 7, 7, 7)
B = [(1, 3)] + [tuple(range(n+1)) for n in m[1:]]
size = prod(map(len, B))
ALL = (1 << size)-1
A = []
for i, (n, values) in enumerate(zip(m, B)):
    stride = prod(len(v) for v in B[i+1:])
    period = stride*len(values)
    repeat = ALL // ((1 << period)-1)
    masks = [(((1 << stride)-1) << (j*stride))*repeat for j in range(len(values))]
    mod = 4 if i == 0 else 2
    table = []
    for h in range(n+1):
        row = [0]*mod
        for b, mask in zip(values, masks):
            lo, hi = interval(n, b, h)
            for x in range(mod):
                if lo + (x-lo) % mod <= hi:
                    row[x] |= mask
        table.append(row)
    A.append(table)

hist = Counter()
for tail in product(range(q), repeat=r):
    u = ((-sum(tail)) % q,) + tail
    hits = []
    for s in range(q):
        hit = 0
        for h in totals(q, r, u, s, m):
            even, odd = ALL, 0
            for i in range(1, r+1):
                e, o = A[i][h[i]]
                even, odd = (even & e) | (odd & o), (even & o) | (odd & e)
            t = A[0][h[0]]
            hit |= (even & t[s]) | (odd & t[(s-2) % q])
        if s == 0:
            assert hit == 0
        else:
            hits.append(hit)
    for pattern in range(8):
        mask = ALL
        for j, hit in enumerate(hits):
            mask &= hit if (pattern >> j) & 1 else ALL ^ hit
        hist[pattern] += mask.bit_count()
assert sum(hist.values()) == size*q**r
print("Exhaustive q=4 r=5; bit j means shift j+1 succeeds:", dict(sorted(hist.items())))
print("Total parameter tuples:", sum(hist.values()), "counterexamples:", hist[0])

# For larger q, compute the signed integer interval before multiplying by 2.
def accepts(q, h, m, b, w, s):
    a, z = interval(m[0], b[0], h[0])
    L = H = 0
    for i in range(1, len(h)):
        lo, hi = interval(m[i], b[i], h[i])
        if w[i] < 0:
            lo, hi = -hi, -lo
        L += lo
        H += hi
    if a < z:  # adjacent t_0 values fill the parity gaps
        low = a+2*L
        return low + (s-low) % q <= z+2*H
    return (s-a) % 2 == 0 and L + ((s-a)//2-L) % (q//2) <= H

def indexed_counts(q, r, u, m, b, w):
    result = []
    for s in range(q):
        count = 0
        for h in totals(q, r, u, s, m):
            dp = [1] + [0]*(q-1)
            for n, bi, hi, wi in zip(m, b, h, w):
                lo, up = interval(n, bi, hi)
                nxt = [0]*q
                for t in range(lo, up+1):
                    ways = comb(bi, t)*comb(n-bi, hi-t)
                    for x, c in enumerate(dp):
                        nxt[(x+wi*t) % q] += c*ways
                dp = nxt
            count += dp[s]
        result.append(count)
    return result

rng = Random(20261203)
for q, r in [(8, 5), (16, 7)]:
    m = (q, q-1) + (2*q-1,)*(r-1)
    dist = Counter()
    best = None
    for _ in range(256):
        tail = tuple(rng.randrange(q) for _ in range(r))
        u = ((-sum(tail)) % q,) + tail
        w = (1,) + tuple(rng.choice((-2, 2)) for _ in tail)
        b = (rng.randrange(1, q, 2),) + tuple(
            rng.choice((0, 1, n-1, n, rng.randrange(n+1))) for n in m[1:])
        good = tuple(s for s in range(q) if any(
            accepts(q, h, m, b, w, s) for h in totals(q, r, u, s, m)))
        assert 0 not in good
        dist[len(good)] += 1
        if best is None or len(good) < len(best[0]):
            best = (good, u, b, w)
    good, u, b, w = best
    counts = indexed_counts(q, r, u, m, b, w)
    assert tuple(s for s, c in enumerate(counts) if c) == good
    print("q,r =", (q, r), "successful-shift histogram:", dict(sorted(dist.items())))
    print("Fewest-shift example: u =", u, "b =", b, "w =", w,
          "indexed counts by shift =", counts, "N_rq =", sum(counts))
```
