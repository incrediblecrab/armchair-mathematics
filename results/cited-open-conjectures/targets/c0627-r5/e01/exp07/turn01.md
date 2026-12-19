```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor
from random import Random

# Bit i represents suffix coordinate i+1. In a bucket, the four possible
# suffixes are 1, 3, 5, 7 shifted left by the bucket index.
patterns = (1, 3, 5, 7)

@lru_cache(None)
def transfers(mask):
    ps = [p for j, p in enumerate(patterns) if mask >> j & 1]
    tab = [Counter() for _ in range(4)]
    for xs in product(range(4), repeat=len(ps)):
        length = sum(xs)
        b = sum(x for p, x in zip(ps, xs) if p & 2) % 4
        c = sum(x for p, x in zip(ps, xs) if p & 4) % 4
        w = 1
        for x in xs:
            w *= (1, 3, 3, 1)[x]
        tab[length % 4][b, c, length] += w
    return tuple(tuple((*key, w) for key, w in t.items()) for t in tab)

def counts(r, A):
    d = r - 1
    assert len(A) == (7*r-5)//3 and 3*len(A)+5 == 7*r
    buckets = [sum(1 << j for j, p in enumerate(patterns) if p << i in A)
               for i in range(d)]
    assert sum(m.bit_count() for m in buckets) == len(A)
    B = (0, 1, 2, 1 << (d-2), 1 << (d-1))
    # Pack the polynomial in selected length in base 2**width.
    # Even the sum of all indexed high-term choices is less than this base.
    width = 3*len(A)+1
    ans = []
    for I in [()] + list(combinations(B, 4)):
        t = 4*r-len(I)
        keep = (1 << (width*(t+1)))-1
        target = reduce(xor, I, 0)
        dp = {(0, 0): 1}
        for i, mask in enumerate(buckets):
            nxt = defaultdict(int)
            want = 2*((target >> i) & 1)
            tab = transfers(mask)
            for (a, b), poly in dp.items():
                for h, c, length, weight in tab[(want-a) % 4]:
                    nxt[(b+h) % 4, c] += (poly*weight) << (width*length)
            dp = {key: val & keep for key, val in nxt.items() if val & keep}
        assert not (dp.keys() - {(0, 0)})
        ans.append(dp.get((0, 0), 0) >> (width*t))
    return tuple(ans)

def candidates(r, trials):
    rng = Random(41000+r)
    d, n = r-1, (7*r-5)//3
    pool = [p << i for i in range(d) for p in patterns if p << i < 1 << d]
    def lo(v):
        return (v & -v).bit_length()-1
    seen = set()
    def add(seq):
        seen.add(tuple(sorted(seq)))
    add(pool[:n])
    add(pool[-n:])
    for f in (int.bit_count, int.bit_length, lambda v: v.bit_length()-lo(v)):
        for sign in (-1, 1):
            add(sorted(pool, key=lambda v: (sign*f(v), v))[:n])
    for j in range(trials):
        noise = {v: rng.random() for v in pool}
        if j % 4 == 0:
            add(rng.sample(pool, n))
        elif j % 4 == 1:
            # One potential pivot per coordinate, with the extra types crowded
            # toward an endpoint. This can force many multiplicities to zero.
            piv = {rng.choice([v for v in pool if lo(v) == i]) for i in range(d)}
            sign = rng.choice((-1, 1))
            rest = sorted(set(pool)-piv, key=lambda v: (sign*lo(v), noise[v]))
            add(piv | set(rest[:n-d]))
        elif j % 4 == 2:
            cuts = [i for i in range(1, d) if rng.randrange(3) == 0]
            add(sorted(pool, key=lambda v: (
                sum(lo(v) < i < v.bit_length() for i in cuts), noise[v]))[:n])
        else:
            coord_weights = [rng.randrange(8) for _ in range(d)]
            add(sorted(pool, key=lambda v: (
                sum(coord_weights[i] for i in range(lo(v), v.bit_length())
                    if v >> i & 1), noise[v]))[:n])
    return sorted(seen)

for r, trials in ((11, 120), (17, 72), (23, 40), (29, 24), (35, 12), (47, 8)):
    histogram = Counter()
    best = None
    supports = candidates(r, trials)
    for A in supports:
        ns = counts(r, set(A))
        histogram[sum((x > 0) << j for j, x in enumerate(ns))] += 1
        record = (sum(ns), A, ns)
        if best is None or record < best:
            best = record
        if not sum(ns):
            print("CANDIDATE", "r =", r, "suffix masks =", A, "six counts =", ns,
                  flush=True)
            raise SystemExit
    print("r =", r, "supports =", len(supports),
          "feasible-case mask histogram =", dict(sorted(histogram.items())),
          "minimum indexed N =", best[0], flush=True)
    if r == 11:
        print("rank-11 minimizer masks =", best[1], "six indexed counts =", best[2],
              flush=True)
```
