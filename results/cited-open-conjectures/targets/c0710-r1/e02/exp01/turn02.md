```python
from math import isqrt, prod
from collections import Counter
import numpy as np

# Continue immediately after the completed q/R^2 <= 16 sweep.
T, K = 128, 8
assert 8*prod((3,5,7,11,13,17,19)) > T*4**(K+1)
# For k>=9 the least q with R=2^k is 8 times the product of the
# first k-2 odd primes. Its ratio increases with k.
cap = T*4**K
prime = np.ones(cap+1, dtype=bool)
prime[:2] = False
for p in range(2, isqrt(cap)+1):
    if prime[p]:
        prime[p*p::p] = False
small = list(map(int, np.flatnonzero(prime[:isqrt(cap)+1])[1:]))
k_tab = np.zeros(cap+1, dtype=np.uint8)
k_tab[4::4] += 1
k_tab[8::8] += 1
for p in np.flatnonzero(prime)[1:]:
    k_tab[p::p] += 1

jobs = []
for lo in range(10001, cap+1, 65536):
    qq = np.arange(lo, min(lo+65536, cap+1), dtype=np.int64)
    kk = k_tab[qq].astype(np.int64)
    rr = 1 << (2*kk)
    for q, k in zip(qq[(16*rr < qq) & (qq <= T*rr)],
                    kk[(16*rr < qq) & (qq <= T*rr)]):
        q, k = int(q), int(k)
        assert k <= K
        jobs.append((q << (2*(K-k)), q, k))
jobs.sort()
print("additional moduli:", len(jobs), "largest q:", max(q for _,q,_ in jobs), flush=True)

def divisor_bounds(q):
    # For each possible R(d), find the largest divisor d of q with that
    # root count. Any m roots have diameter >= d*floor((m-1)/R(d)).
    z = q
    v = 0
    while z % 2 == 0:
        v += 1
        z //= 2
    factors = []
    for p in small:
        if p*p > z:
            break
        if z % p == 0:
            power = 1
            while z % p == 0:
                z //= p
                power *= p
            factors.append(power)
    if z > 1:
        factors.append(z)
    twos = [(1, 2 if v else 1)]
    if v >= 2:
        twos.append((2, 4))
    if v >= 3:
        twos.append((4, 2**v))
    ans = {}
    d, r = 1, 1
    for f in [1] + sorted(factors, reverse=True):
        d *= f
        if f != 1:
            r *= 2
        for h, t in twos:
            ans[h*r] = max(ans.get(h*r, 0), t*d)
    return ans

ms = np.arange(5, 10*(1 << K), dtype=np.int64)
js = ms//2
bs = js*(3*js + np.where(ms%2, 1, -1))//2

def square_indices(N, q, a):
    return [n for n in range(N) if isqrt(a+n*q)**2 == a+n*q]

def search(q, k, st):
    R = 1 << k
    ds = divisor_bounds(q)
    assert ds[R] == q and max(ds) == R
    m, b = ms[:10*R-5], bs[:10*R-5]
    gap = m-1
    for h, d in ds.items():
        gap = np.maximum(gap, d*((m-1)//h))
    # A hit needs (2*x+gap)*gap <= q*(b_m-1).
    budget = q*(b-1)
    xmax = np.minimum(q, (budget-gap*gap)//(2*gap))
    ok = xmax >= 1
    st["moduli"] += 1
    if not np.any(ok):
        st["excluded_by_diameter"] += 1
        return False
    m, b, xmax, budget = m[ok], b[ok], xmax[ok], budget[ok]
    st["surviving_modulus_size_pairs"] += len(m)
    # This prefix includes the end of every possible winning window.
    ymax = isqrt(int(np.max(xmax*xmax + budget)))
    x = np.arange(1, ymax+1, dtype=np.int64)
    x = x[np.gcd(x, q) == 1]
    a = x*x % q
    order = np.argsort(a, kind="stable")
    x, a = x[order], a[order]
    for mi, bi, xi, lim in zip(m, b, xmax, budget):
        s = int(mi)-1
        if s >= len(x):
            continue
        ii = np.flatnonzero((a[s:] == a[:-s]) & (x[:-s] <= xi))
        st["windows_evaluated"] += ii.size
        start, end = x[ii], x[ii+s]
        hits = np.flatnonzero((end-start)*(end+start) <= lim)
        if hits.size:
            w = int(start[hits[0]])
            N = int(bi)
            ours, ref = square_indices(N,q,w*w), square_indices(N,24,1)
            assert len(ours) >= mi and len(ref) == mi-1
            print("HIT (N,q,a):", (N,q,w*w), "square indices:", ours,
                  "benchmark indices:", ref, "exact counts:", (len(ours),len(ref)))
            return True
    return False

total = Counter()
i = 0
for upper in (24, 32, 48, 64, 96, 128):
    st = Counter()
    while i < len(jobs) and jobs[i][0] <= upper*4**K:
        _, q, k = jobs[i]
        if search(q, k, st):
            raise SystemExit
        i += 1
    total.update(st)
    print("exhausted through ratio", upper, "new band:", dict(st), flush=True)
assert i == len(jobs)
print("NO HIT. Totals for 16 < q/R^2 <= 128 and q > 10000:", dict(total))
```
