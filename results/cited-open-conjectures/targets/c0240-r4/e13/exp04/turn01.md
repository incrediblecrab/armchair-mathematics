```python
from collections import Counter
from itertools import product

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def experiment(n, s, k, seed=False):
    lengths = (k + 2, k + 1, k)
    starts = (0, s, 2 * s)
    assert min(s - lengths[0], s - lengths[1], n - 2*s - k) >= k + 2
    D = [a + i for a, L in zip(starts, lengths) for i in range(L)]
    d, full = len(D), (1 << n) - 1
    target = 1 << d

    def rot(p, t):
        t %= n
        return ((p << t) & full) | (p >> (n - t))

    block = sum(1 << x for x in D)
    blocks = [rot(block, t) for t in range(n)]
    assert len(set(blocks)) == n
    point = [sum(1 << ((x - a) % n) for a in D) for x in range(n)]

    # local[p] counts holes with exact witness mask p inside block zero.
    local = Counter({full: 1})
    for a, L in zip(starts, lengths):
        spans = Counter({full: 1})
        for i in range(L):
            p = full
            for j in range(i, L):
                p &= point[a + j]
                assert p == point[a + i] & point[a + j]
                spans[p] += 1 << max(0, j - i - 1)
        nxt = Counter()
        for p, w in local.items():
            for q, v in spans.items():
                nxt[p & q] += w * v
        local = nxt
    assert sum(local.values()) == target and all(p & 1 for p in local)

    if seed:
        direct = Counter()
        x = block
        while True:
            p = sum(1 << t for t, b in enumerate(blocks) if not x & ~b)
            direct[p] += 1
            if not x:
                break
            x = (x - 1) & block
        assert local == direct

    # A translated exact mask has the same weight. Do not add a hole
    # again when a second containing block gives the very same mask.
    reps, weights = [], {}
    for p, w in local.items():
        if p in weights:
            assert weights[p] == w
            continue
        reps.append(p)
        for t in range(n):
            q = rot(p, t)
            assert weights.setdefault(q, w) == w
    assert sum(q.bit_count()*w for q, w in weights.items()) == n*target
    levels = {}
    for q, w in weights.items():
        levels.setdefault(q.bit_count(), []).append((q, w))

    peaks, exceed = {}, []
    for p in reps:
        m = p.bit_count()
        if m < 3:
            continue
        u = sum(w for j, items in levels.items() if j >= m
                for q, w in items if q & p)
        if m not in peaks or u > peaks[m][0]:
            peaks[m] = (u, p)
        if u > target:
            exceed.append((u, m, tuple(bits(p))))
    u, m, p = max((u, m, p) for m, (u, p) in peaks.items())
    print((n,s,k), "star", target, "peak_m>=3", (u,m,tuple(bits(p))),
          "oversized_orbits", len(exceed), "top_excess", sorted(exceed, reverse=True)[:2],
          flush=True)
    if seed:
        anchor = (0,1,9,10,18,19)
        p = full
        for a in anchor:
            p &= point[a]
        print("seed anchor", anchor, "shifts", tuple(bits(p)), "exact_mask_weight", weights[p],
              "pool_min3", sum(w for q,w in weights.items() if q & p and q.bit_count() >= 3))
        print("seed mask count / hole count by witness cardinality",
              {j:(len(v),sum(w for _,w in v)) for j,v in sorted(levels.items())})
        print("seed upper bounds by minimum witness cardinality",
              {m:u for m,(u,p) in sorted(peaks.items())}, flush=True)

experiment(27, 9, 2, True)
for n in (24, 25, 26, 28, 29, 30, 33):
    experiment(n, 9, 2)
for k, delta in product(range(3, 8), (-1, 0, 1)):
    s = 2*k + 5
    experiment(3*s + delta, s, k)
```
