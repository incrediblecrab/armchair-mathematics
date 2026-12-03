```python
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from math import comb, lcm

def search(n):
    stride = n + 1
    M = 1 << n
    R = n * (n + 1) // 2
    D = lcm(*range(1, R + 1))
    parts = [tuple(k for k in range(n, 0, -1) if m >> (k-1) & 1)
             for m in range(M)]
    sd = [sum(((1 << a)-1) << (r*stride+r) for r, a in enumerate(p))
          for p in parts]
    ix = {s: m for m, s in enumerate(sd)}
    size = [s.bit_count() for s in sd]
    ordered = sorted(range(M), key=size.__getitem__)
    edges = []
    for r in range(n):
        for c in range(r, n):
            b = 1 << (r*stride+c)
            for m, s in enumerate(sd):
                if not s & b and (s | b) in ix:
                    edges.append((m, ix[s | b]))

    # Each padded bit lane represents one row. Its high bit records
    # nonemptiness after subtraction, with no borrow between rows.
    ones = sum(1 << (r*stride) for r in range(n))
    guard = ones << n
    def occupied(s):
        return ((s | guard) - ones) & guard

    stats = [Counter() for _ in range(n+1)]
    minima = {}
    negative = None
    scale = [0] + [D//j if j & 1 else -(D//j) for j in range(1, R+1)]
    for m, low in enumerate(sd):
        targets = [u for u in ordered if sd[u] & low == low]
        ids = [-1]*M
        for a, u in enumerate(targets):
            ids[u] = a
        E = [(ids[a], ids[b]) for a, b in edges if ids[a] >= 0]
        area = [size[u]-size[m] for u in targets]
        v = [0]*len(targets)
        v[0] = 1
        score = [0]*len(v)
        for k in range(1, area[-1]+1):
            w = v.copy()
            for a, b in E:
                w[b] += w[a]
            first = bisect_left(area, k)
            before = bisect_left(area, k-1)
            w[before:first] = [0]*(first-before)
            f = scale[k]
            for a in range(first, len(w)):
                w[a] -= v[a]
                score[a] += f*w[a]
            if k == 1:
                assert all(z == 1 for z in w[1:])
            v = w
        for a in range(1, len(targets)):
            u, x = targets[a], score[a]
            s = sd[u] ^ low
            rows = occupied(s)
            bridges = occupied(s & (s >> stride))
            connected = bridges == rows ^ (1 << (rows.bit_length()-1))
            lo = (s & ~((s << 1) | (s << stride))).bit_count()
            hi = (s & ~((s >> 1) | (s >> stride))).bit_count()
            many = connected and min(lo, hi) >= 3
            width = parts[u][0]
            sign = (x > 0) - (x < 0)
            for group, include in (("all", True), ("connected", connected),
                                   ("many", many)):
                if include:
                    stats[width][group, sign] += 1
                    if x > 0:
                        key = width, group
                        item = x, area[a], m, u
                        if key not in minima or item < minima[key]:
                            minima[key] = item
            if not connected:
                assert x == 0
            if x < 0:
                item = not many, area[a], width, m, u, x
                if negative is None or item < negative:
                    negative = item

    cumulative = Counter()
    for width in range(1, n+1):
        cumulative.update(stats[width])
        total = sum(cumulative["all", sign] for sign in (-1, 0, 1))
        assert total + (1 << width) == comb(2*width+1, width)
        if width < 9:
            continue
        print("staircase", width, "nonempty intervals", total)
        for group in ("all", "connected", "many"):
            counts = tuple(cumulative[group, sign] for sign in (-1, 0, 1))
            x, area, m, u = min(item for (w, g), item in minima.items()
                                if w <= width and g == group)
            print(group, "negative/zero/positive", counts, "least positive",
                  Fraction(x, D), "lambda/mu", parts[u], parts[m], "cells", area)
        if width == 9:
            assert cumulative["connected", 1] == 62230
            assert cumulative["many", 1] == 11145

    if negative is not None:
        _, N, _, m, u, x = negative
        interval = [s for s in sd if s & sd[m] == sd[m] and s & sd[u] == s]
        pred = [[i for i, p in enumerate(interval) if p != q and p & q == p]
                for q in interval]
        v = [int(s == sd[m]) for s in interval]
        j = interval.index(sd[u])
        chains = []
        for _ in range(N):
            v = [sum(v[i] for i in p) for p in pred]
            chains.append(v[j])
        value = sum(Fraction((-1)**i * c, i+1) for i, c in enumerate(chains))
        assert value == Fraction(x, D) < 0
        print("negative certificate: lambda, mu, chains, linear coefficient",
              parts[u], parts[m], chains, value)

search(11)
```
