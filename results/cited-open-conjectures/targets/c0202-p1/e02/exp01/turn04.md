```python
# Audit a discarded pair from the n=38 search: distinguish "not primitive"
# from "an odd-prime power." Compute C independently by counting the orbit
# sizes of all first occurrences up to the right endpoint, directly in BRGC.
from math import gcd
import numpy as np

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    t = 0
    while x:
        t ^= x
        x >>= 1
    return t

def rotations(n, x):
    m = (1 << n) - 1
    return [((x << k) & m) | (x >> (n-k)) for k in range(n)]

def orbit_ranks(n, x):
    return [rank(z) for z in rotations(n, x)]

def audit(n, x, upper):
    u, v = rank(x), rank(upper)
    m = (1 << n) - 1
    first = np.zeros(v+1, dtype=np.int64)
    for start in range(1, v+1, 32768):
        end = min(start+32768, v+1)
        t = np.arange(start, end, dtype=np.int64)
        z = t ^ (t >> 1)
        a = z.copy()
        ok = (z != m)
        period = np.full(t.shape, n, dtype=np.int64)
        for k in range(1, n):
            a = ((a << 1) & m) | (a >> (n-1))
            s = a.copy()
            j = 1
            while j < n:
                s ^= s >> j
                j *= 2
            ok &= (t <= s)
            if n % k == 0:
                period[(z == a) & (period == n)] = k
        first[start:end] = np.where(ok, period, 0)
    removed = np.cumsum(first)
    def C(t):
        return (1 << n)-2-int(removed[t-1])
    target = C(u+1)
    lo, hi = u+1, v
    assert target > C(v+1)
    while lo < hi:
        mid = (lo+hi)//2
        if C(mid+1) < target:
            hi = mid
        else:
            lo = mid+1
    w, y = lo, gray(lo)
    assert w == v
    minima = min(orbit_ranks(n,x)), min(orbit_ranks(n,y))
    period = len(set(rotations(n,x)))
    neighbors = [min(orbit_ranks(n, x ^ (1 << i))) for i in range(n)]
    d = min((x ^ a).bit_count() for a in rotations(n,y))
    assert minima == (u,w) and d > 1 and not any(u < b <= v for b in neighbors)
    assert C(u+1) == C(w) > C(w+1)
    assert first[u] == period and first[w] == len(set(rotations(n,y)))
    skipped = [(r, min(orbit_ranks(n,gray(r)))) for r in range(u+1,w)]
    assert all(b < r for r,b in skipped)
    print("AUDIT", dict(n=n, x=f'{x:0{n}b}', y=f'{y:0{n}b}', minima=minima, w=w,
          primitive_root=f'{x:0{n}b}'[:period], period=period, exponent=n//period,
          C_u1=C(u+1), C_w=C(w), C_w1=C(w+1), distance=d,
          min_neighbor=min(neighbors), max_neighbor=max(neighbors),
          skipped_rank_and_rotation_min=skipped), flush=True)

audit(9, gray(113), gray(146))
audit(38, int(('0'*18+'1')*2, 2), int(('0'*17+'11')*2, 2))

def primitive_words(n):
    return (1 << n) - sum(primitive_words(d) for d in range(1,n) if n%d == 0)

for n, last in [(38,109951162777), (39,183251937962),
                (40,439804651110), (41,733007751850)]:
    total = sum(1 << gcd(k,n) for k in range(n))//n - 2
    primitive = primitive_words(n)//n
    last_primitive = len(set(rotations(n,gray(last)))) == n
    print("DENOMINATOR", n, "all_internal_pairs", total-1,
          "primitive_predecessor_pairs", primitive-int(last_primitive), flush=True)
```
