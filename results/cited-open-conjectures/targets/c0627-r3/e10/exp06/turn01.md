```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# F8 = F2[t]/(t^3+t+1); each field element is written low bit first.
def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 11
    return z

def cube(x):
    return mul(x, mul(x, x))

sites = [x | (cube(x ^ shift) << 3) for shift in (0, 1) for x in range(8)]
assert len(set(sites)) == 16
xy = [tuple((s >> j) & 1 for j in range(6)) for s in sites for _ in range(3)]
xy.append((0,)*6)  # Test this singleton; a conflict not using it covers every singleton.
K, n = 28, len(xy)
assert n == 49

# Bits of a state set are indexed by base-four group coordinates.
G = 4**7
ALL = (1 << G) - 1
@lru_cache(None)
def steps(g):
    out = []
    for j, a in enumerate(g):
        if a:
            s = 4**j
            copies = ALL // ((1 << (4*s)) - 1)
            lo = ((1 << ((4-a)*s)) - 1) * copies
            out.append((lo, ALL ^ lo, a*s, (4-a)*s))
    return out

def shift(bits, ops):
    for lo, hi, f, b in ops:
        bits = ((bits & lo) << f) | ((bits & hi) >> b)
    return bits

def witness(marks, h):
    g = [v + (((marks >> i) & 1) + 2*((h >> i) & 1),) for i, v in enumerate(xy)]
    order = sorted(range(n), key=lambda i: (i == 48, (marks >> i) & 1, i))
    hist = [[1] + [0]*K]
    for pos, i in enumerate(order, 1):
        prev = hist[-1]
        cur = prev.copy()
        ops = steps(g[i])
        for k in range(1, min(pos, K)+1):
            cur[k] |= shift(prev[k-1], ops)
        hist.append(cur)
        if not (cur[K] & 1):
            continue
        target, k, mask = 0, K, 0
        for t in range(pos, 0, -1):
            if (hist[t-1][k] >> target) & 1:
                continue
            u = order[t-1]
            mask |= 1 << u
            target = sum(((((target >> (2*j)) & 3) - a) % 4) << (2*j)
                         for j, a in enumerate(g[u]))
            k -= 1
        assert k == target == 0 and mask.bit_count() == K
        assert all(sum(g[u][j] for u in range(n) if mask >> u & 1) % 4 == 0
                   for j in range(7))
        return mask
    return None

def exact_count(marks, h):
    d = np.zeros((K+1,) + (4,)*7, dtype=np.uint64)
    d[(0,)*8] = 1
    for i, v in enumerate(xy):
        g = v + (((marks >> i) & 1) + 2*((h >> i) & 1),)
        k = min(i+1, K)
        d[1:k+1] += np.roll(d[:k], g, axis=(1,2,3,4,5,6,7))
    return int(d[(K,) + (0,)*7])

pool = []
known = set()
def equation(w, marks):
    b = (w & marks).bit_count()
    return None if b & 1 else (w << 1) | (1 ^ (b // 2))

def insert(base, row, tag):
    if row is None:
        return 0
    while row > 1:
        p = row.bit_length()-1
        if p not in base:
            base[p] = (row, tag)
            return 0
        r, t = base[p]
        row ^= r
        tag ^= t
    return tag if row else 0

def solution(base):
    x = 1
    for p, (r, _) in sorted(base.items()):
        if (r & x).bit_count() & 1:
            x |= 1 << p
    return x >> 1

def from_pool(marks, body_only=False):
    base = {}
    for j, w in enumerate(pool):
        if body_only and w >> 48:
            continue
        conflict = insert(base, equation(w, marks), 1 << j)
        if conflict:
            return base, conflict
    return base, 0

# All indexed mark placements modulo permutations of the three copies at each site.
cases = [(3*a, 3*a+1) for a in range(16)]
cases += [(3*a, 3*b) for a, b in combinations(range(16), 2)]
cases += [(3*a, 48) for a in range(16)]
start = time.monotonic()
stats, ranks, survivors, done = Counter(), Counter(), [], []
for a, b in cases:
    marks = (1 << a) | (1 << b)
    base, conflict = from_pool(marks)
    while not conflict:
        h = solution(base)
        w = witness(marks, h)
        if w is None:
            c = exact_count(marks, h)
            assert c == 0
            survivors.append((a, b, hex(h), c))
            break
        assert w not in known
        known.add(w)
        j = len(pool)
        pool.append(w)
        oldrank = len(base)
        conflict = insert(base, equation(w, marks), 1 << j)
        assert conflict or len(base) == oldrank+1
    if conflict:
        cert = [w for j, w in enumerate(pool) if conflict >> j & 1]
        r = 0
        for w in cert:
            r ^= equation(w, marks)
        assert r == 1
        ranks[len(base)] += 1
        stats["inconsistent"] += 1
        if not done:
            print("first conflict: marks", (a,b), "28-index masks (hex, bit 0 = first index)",
                  [hex(w) for w in cert], flush=True)
    done.append((a,b))
    if time.monotonic() - start > 205:
        break

universal, pending = Counter(), []
for a, b in cases:
    marks = (1 << a) | (1 << b)
    _, c = from_pool(marks, body_only=True)
    kind = "one mark on singleton" if b == 48 else "same triple" if a//3 == b//3 else "distinct triples"
    if c:
        universal[kind] += 1
    else:
        pending.append((a,b))
print("sites encoded x+8y:", sites)
print("completed", len(done), "of", len(cases), "inconsistent", stats["inconsistent"],
      "distinct DP witnesses", len(pool), "body-only witnesses", sum(w < 1<<48 for w in pool))
print("rank at contradiction:", sorted(ranks.items()))
print("arbitrary-singleton exclusions by mark type:", dict(universal))
print("not yet excluded for arbitrary singleton:", pending)
print("49-term survivors for the tested zero singleton (marks, high-bit mask, unrestricted N28):", survivors)
```
