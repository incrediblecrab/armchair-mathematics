```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
linear = tuple(2*m+1 for m in range(7))
triangle = tuple(comb(m+2, 2) for m in range(7))

# For fixed b, cap every a_i at b+1. In a stretched LR tableau the
# content-partition increment from one skew row is a horizontal strip.
# Its non-1 boxes lie in distinct columns <= Mb and <= the previous
# number of 1s. A capped long row thus still has >= M ones at its left,
# and the cumulative number of ones after it is >= M(b+1). Removing
# excess ones preserves both M-cell overlaps and all later ballot tests.
# Adding those ones back is inverse. Thus the finite box represents
# *unbounded* row lengths, simultaneously at every stretch.

@lru_cache(maxsize=180000)
def lower(A, B, C, D, x, y, z):
    s, t = x+y, x+y+z
    ans = 0
    for v in range(C, B+1):
        k = min(t-v, s) - max(v, s-v, x, y)
        lo, hi = max(D, t-v-A), min(C, t-v-B, k)
        if lo <= hi:
            ans += (hi-lo+1)*(2*k+2-lo-hi)//2
    return ans

@lru_cache(maxsize=180000)
def K(shape, d):
    A, B, C, D = shape
    x, y, z, u, v = d
    if A < x or A+B < x+y or A+B+C < x+y+z:
        return 0
    if v == 0:
        return lower(A, B, C, D, x, y, z)
    s = x+y+z+u
    ans = 0
    for h4 in range(max(0, D-v), min(D, u)+1):
        for h3 in range(max(D, C-v), min(C, s-h4-x-y)+1):
            rem = s-h3-h4
            for h2 in range(max(C, rem-A), min(B, rem-max(B, x))+1):
                ans += lower(rem-h2, h2, h3, h4, x, y, z)
    return ans

def desc(d):
    return tuple(sorted(d, reverse=True))

@lru_cache(maxsize=24000)
def terms(a, m):
    out = Counter()
    for mask in range(16):
        d, first = [], 0
        for i in range(5):
            if i == 4 or mask & (1 << i):
                r = i-first
                d.append(m*sum(a[first:i+1])-(m-1)*r)
                d.extend([m-1]*r)
                first = i+1
        out[desc(d)] += (-1)**(4-mask.bit_count())
    return [(d,w) for d,w in out.items() if w]

def F(a, mu, m):
    if not m:
        return 1
    shape = tuple(m*t for t in mu)
    return sum(w*K(shape,d) for d,w in terms(a,m))

def cert(a, mu, m):
    lam = tuple(sum(t-1 for t in a[i+1:]) for i in range(5))
    nu = tuple(t+s for t,s in zip(a,lam))
    shape = tuple(m*t for t in mu)
    print("CERT a lambda mu nu M", a, lam, mu, nu, m,
          [(d,w,K(shape,d)) for d,w in terms(a,m) if K(shape,d)], flush=True)

@lru_cache(None)
def templates(pattern):
    all_orders = set(permutations(pattern))
    orders = sorted(p for p in all_orders if p <= p[::-1])
    edges = sorted({(x,y) for i,x in enumerate(pattern) for y in pattern[i+1:]})
    ei = {e:i for i,e in enumerate(edges)}
    mat = np.zeros((len(orders),len(edges)), dtype=np.int64)
    for i,p in enumerate(orders):
        for x,y in zip(p,p[1:]):
            mat[i,ei[min(x,y),max(x,y)]] += 1
    return orders, edges, mat, len(all_orders)

def test_b(b):
    counts = Counter()
    for a0 in combinations_with_replacement(range(2,b+2), 5):
        if monotonic()-start > 260:
            return None
        n = sum(a0)
        mus = [(n-b-c-1,b,c,1) for c in range(max(1,4-b),min(b,n-1-2*b)+1)]
        if not mus:
            continue
        vals = sorted(set(a0))
        pattern = tuple(vals.index(x) for x in a0)
        orders, edges, mat, norders = templates(pattern)
        counts["tested"] += norders*len(mus)
        # At scale 1, no terms merging twice contribute for a four-row mu.
        base = np.array([K(mu,a0[::-1]) for mu in mus], dtype=np.int64)
        if base.max() < 3:
            continue
        merged = []
        for i,j in edges:
            x,y = vals[i],vals[j]
            d = list(a0)
            d.remove(x)
            d.remove(y)
            merged.append(desc(d+[x+y,0]))
        costs = np.array([[K(mu,d) for mu in mus] for d in merged], dtype=np.int64)
        for i,j in zip(*np.where(base-mat@costs == 3)):
            a = tuple(vals[k] for k in orders[i])
            mu = mus[j]
            w = 1 if a == a[::-1] else 2
            s = (1,3)+tuple(F(a,mu,m) for m in range(2,7))
            if s not in (linear, triangle):
                print("MISMATCH", a, mu, s, flush=True)
                cert(a,mu,1)
                for m in range(2,14):
                    if F(a,mu,m) not in (2*m+1,comb(m+2,2)):
                        cert(a,mu,m)
                        break
                raise SystemExit
            counts["linear" if s == linear else "triangle"] += w
            counts["unbounded reps"] += w*(a0[-1] == b+1)
            counts["size>40"] += w*(n > 40)
            counts["1<c<b"] += w*(1 < mu[2] < b)
            counts["c=1"] += w*(mu[2] == 1)
            counts["b=c"] += w*(mu[2] == b)
            if a0[-1] == b+1 and not example:
                example.append((a,mu))
    return counts

example = []
totals = Counter()
last = 1
for b in range(2,23):
    q = test_b(b)
    if q is None:
        break
    last = b
    totals.update(q)
    print("b", b, "ordered capped reps", dict(q),
          "elapsed", round(monotonic()-start,1), flush=True)
    K.cache_clear()
    lower.cache_clear()
    terms.cache_clear()
print("COMPLETE through b =", last, "totals =", dict(totals), flush=True)
if example:
    a,mu = example[0]
    idx = a.index(mu[1]+1)
    long = tuple(x+1000*(j==idx) for j,x in enumerate(a))
    longmu = (mu[0]+1000,)+mu[1:]
    print("unbounded example; capped and extended", a, mu, long, longmu, flush=True)
    for m in range(1,7):
        assert F(a,mu,m) == F(long,longmu,m) == comb(m+2,2)
    cert(long,longmu,1)
    cert(long,longmu,2)
```
