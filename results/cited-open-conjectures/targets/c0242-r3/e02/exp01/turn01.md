```python
from math import comb, isqrt, prod
from functools import lru_cache
from collections import Counter

lo, hi = 8193, 16384
prime = bytearray(b"\1") * (hi + 2)
prime[:2] = b"\0\0"
for p in range(2, isqrt(hi + 1) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((hi + 1 - p*p)//p + 1)

divs = [[] for _ in range(hi + 1)]
for p in range(3, hi + 1, 2):
    if prime[p]:
        for v in range(p, hi + 1, p):
            divs[v].append(p)

@lru_cache(None)
def digits(r, p):
    return () if not r else (r % p,) + digits(r // p, p)

@lru_cache(maxsize=8192)
def lucas_row(r, p):
    row = [(0, 1)]
    place = 1
    for d in digits(r, p):
        fac = [((-1)**i * comb(d, i)) % p for i in range(d + 1)]
        row = [(b + i*place, w*f % p) for b, w in row for i, f in enumerate(fac)]
        place *= p
    return row

@lru_cache(maxsize=8192)
def forced_pairs(p, weights):
    m = len(weights)
    assert sum(weights) % p == 0
    if m < 2 or m >= p + 1:
        return ()
    full = (1 << p) - 1

    def add(s, w):
        return s | ((s << w) & full) | (s >> (p - w))

    # Three disjoint complete subset-sum lists survive any two deletions.
    s, blocks = 1, 0
    for w in weights:
        s = add(s, w)
        if s == full:
            blocks += 1
            if blocks == 3:
                return ()
            s = 1

    out = []
    seen = {}
    for i, a in enumerate(weights):
        for j in range(i + 1, m):
            b = weights[j]
            key = (min(a, b), max(a, b))
            if key not in seen:
                target = 1 << (-a % p)
                s = 1
                for k, w in enumerate(weights):
                    if k != i and k != j:
                        s = add(s, w)
                        if s & target:
                            break
                # If i=1,j=0 is impossible, complementation rules out i=0,j=1.
                seen[key] = not (s & target)
            if seen[key]:
                out.append((i, j))
    return tuple(out)

def rank_dimension(n):
    rows = []
    for h in range(4):
        for p in divs[n-h]:
            if p > h:
                r = (n-h)//p
                size = prod(d + 1 for d in digits(r, p))
                rows.append((size, p, r, h))
    rows.sort()
    parent = {}
    def root(x):
        y = x
        while y in parent:
            y = parent[y]
        while x in parent:
            x, parent[x] = parent[x], y
        return y

    while True:
        before = len(parent)
        for size, p, r, h in rows:
            # One union can remove at most two nonzero coefficients.
            if size - 2*len(parent) >= p + 1:
                continue
            row = lucas_row(r, p)
            for u in range(h + 1):
                coeff = {}
                for b, w in row:
                    v = root(b*p + u)
                    coeff[v] = (coeff.get(v, 0) + w) % p
                items = [(v, w) for v, w in coeff.items() if w]
                for i, j in forced_pairs(p, tuple(w for v, w in items)):
                    x, y = root(items[i][0]), root(items[j][0])
                    if x != y:
                        parent[max(x, y)] = min(x, y)
        if len(parent) == before:
            break

    fixed = 1 + sum(root(v) == root(0) for v in list(parent))
    return n - len(parent), n, len(parent), fixed, len(rows)

eligible = [n for n in range(lo, hi + 1) if not any(prime[n-2:n+2])]
ranked = sorted(map(rank_dimension, eligible))
print("eligible", len(eligible), "dimensions with at least one forced equality",
      sum(bool(x[2]) for x in ranked), "largest number of unions", max(x[2] for x in ranked))
print("36 selected: (remaining bits after F(0)=0, n, independent unions, bits fixed to 0, primes)")
for x in ranked[:36]:
    print(x)
print("selected dimensions =", [x[1] for x in ranked[:36]])
```
