```python
from math import isqrt, prod
from bisect import bisect_right
from collections import Counter
import numpy as np

# Extend the global ratio sweep, then fill any remaining holes up to B.
B, T, K = 100000, 512, 9
small = (3, 5, 7, 11, 13, 17, 19, 23, 29)
P = [prod(small[:j]) for j in range(len(small)+1)]
assert 8*P[8] > max(B, T*4**10)
# For k>=10 the minimum q at R=2^k is 8*P[k-2], and its
# ratio to 4^k increases by a factor at least 29/4 at each step.
shapes = []
for k in range(K+1):
    cap = max(B, T*4**k)
    for v in range(cap.bit_length()):
        t = k - min(2, max(0, v-1))
        if t >= 0 and P[t] <= cap >> v:
            shapes.append((k, v, t, cap >> v))

pmax = max(n//P[t-1] for _, _, t, n in shapes if t)
sieve = np.ones(pmax+1, dtype=bool)
sieve[:2] = False
for p in range(2, isqrt(pmax)+1):
    if sieve[p]:
        sieve[p*p::p] = False
primes = list(map(int, np.flatnonzero(sieve)[1:]))
jobs = []

def generate(k, v, t, lim, i, q, fs):
    if t == 0:
        if q > 10000 and q > 128*4**k:
            jobs.append((q << (2*(K-k)), q, k, v, fs))
        return
    if t == 1:
        for j in range(i, bisect_right(primes, lim)):
            p = z = primes[j]
            while z <= lim:
                generate(k, v, 0, lim//z, j+1, q*z, fs+((p,z),))
                z *= p
        return
    for j in range(i, len(primes)-t+1):
        p = z = primes[j]
        tail = prod(primes[j+1:j+t])
        if z*tail > lim:
            break
        while z*tail <= lim:
            generate(k, v, t-1, lim//z, j+1, q*z, fs+((p,z),))
            z *= p

for k, v, t, n in shapes:
    generate(k, v, t, n, 0, 1 << v, ())
jobs.sort()
assert len({job[1] for job in jobs}) == len(jobs)
kd = np.zeros(B+1, dtype=np.int64)
kd[4::4] += 1
kd[8::8] += 1
for p in primes:
    kd[p::p] += 1
dense = np.arange(10001, B+1)
assert {q for _,q,_,_,_ in jobs if q <= B} == set(
    dense[dense > 128*(1 << (2*kd[dense]))])
print("new moduli:", len(jobs), "largest q:", max(row[1] for row in jobs), flush=True)

M = np.arange(5, (1 << K)+1, dtype=np.int64)
J = M//2
BM = J*(3*J+np.where(M%2, 1, -1))//2

def indices(N, q, a):
    return [n for n in range(N) if isqrt(a+n*q)**2 == a+n*q]

def test(q, k, v, fs, st):
    st["moduli"] += 1
    R = 1 << k
    # For m>R, floor((m-1)/R) >= m/(2R). Here q/R^2>128,
    # so the whole-period diameter already rules out every such m.
    if R < 5:
        st["excluded_by_period"] += 1
        return
    twos = [(1, 2 if v else 1)]
    if v >= 2:
        twos.append((2, 4))
    if v >= 3:
        twos.append((4, 1 << v))
    ds = {}
    u, r = 1, 1
    for z in [1]+sorted((z for _,z in fs), reverse=True):
        u *= z
        if z > 1:
            r *= 2
        for h, e in twos:
            ds[r*h] = max(ds.get(r*h, 0), e*u)
    assert ds[R] == q
    # For m>=5, floor((m-1)/2)>=m/3, floor((m-1)/4)>=m/8.
    if 8*ds[2]**2 >= 27*q or ds[4]**2 >= 24*q:
        st["excluded_by_divisor"] += 1
        return
    m, b = M[:R-4], BM[:R-4]
    gap = m-1
    for h, d in ds.items():
        # Each h gaps advance by >=d, and each remaining gap by >=1.
        gap = np.maximum(gap, d*((m-1)//h) + (m-1)%h)
    budget = q*(b-1)
    xmax = np.minimum(q, (budget-gap*gap)//(2*gap))
    ok = xmax >= 1
    if not np.any(ok):
        st["excluded_by_divisor"] += 1
        return
    m, b, xmax, budget = m[ok], b[ok], xmax[ok], budget[ok]
    st["surviving_modulus_size_pairs"] += len(m)
    ymax = isqrt(int(np.max(xmax*xmax + budget)))
    unit = np.ones(ymax+1, dtype=bool)
    unit[0] = False
    if v:
        unit[::2] = False
    for p, _ in fs:
        unit[::p] = False
    x = np.flatnonzero(unit).astype(np.int64, copy=False)
    a = x*x % q
    order = np.argsort(a, kind="stable")
    x, a = x[order], a[order]
    for mi, bi, xi, lim in zip(m, b, xmax, budget):
        s = int(mi)-1
        if s >= x.size:
            continue
        ii = np.flatnonzero((a[s:] == a[:-s]) & (x[:-s] <= xi))
        st["windows_evaluated"] += ii.size
        left, right = x[ii], x[ii+s]
        win = np.flatnonzero((right-left)*(right+left) <= lim)
        if win.size:
            w, N = int(left[win[0]]), int(bi)
            ours, ref = indices(N,q,w*w), indices(N,24,1)
            assert len(ours) >= mi and len(ref) == mi-1
            print("HIT (N,q,a):", (N,q,w*w), "square indices:", ours,
                  "benchmark indices:", ref, "exact counts:", (len(ours),len(ref)),
                  flush=True)
            raise SystemExit

i = 0
for upper in (192, 256, 384, 512, None):
    st = Counter()
    while i < len(jobs) and (upper is None or jobs[i][0] <= upper*4**K):
        _, q, k, v, fs = jobs[i]
        test(q, k, v, fs, st)
        i += 1
    print("NO HIT through", f"global ratio {upper}" if upper else f"dense q={B}",
          "new band:", dict(st), flush=True)
assert i == len(jobs)
```
