```python
from fractions import Fraction
from math import isqrt
import numpy as np
from sympy import primerange, factorint

# Exact signed deficit S=-4d/r3. Test every still-eligible n == 1 mod 3
# through five million, including both prime and composite squarefree m.
N = 5_000_000
T = 20*N + 2
L = isqrt(T)
assert 2*(2*L+1) < 65536
sq = np.arange(L+1, dtype=np.int64)**2
r2 = np.zeros(T+1, dtype=np.uint16)
r2[0] = 1
r2[sq[1:]] = 4
r2[2*sq[1:isqrt(T//2)+1]] += 4
for x in range(2, L+1):
    y = min(x-1, isqrt(T-x*x))
    if y:
        r2[x*x + sq[1:y+1]] += 8

sf = np.ones(N+1, dtype=bool)
for p in primerange(3, isqrt(10*N+1)+1):
    if p != 5:
        q = p*p
        sf[(-pow(10, -1, q)) % q::q] = False

cuts = (1, 1000, 10000, 100000, 1100000, 2000000, 3500000, N)
stats = [dict(count=0, negative_d=0, zero_d=0, best=None, min_rf=None)
         for _ in range(len(cuts)-1)]
assert (2*L+1)**2 * 2 < 2**31
for c in range(21):
    if c % 3 != 1 or c % 7 not in (0, 1, 2, 5):
        continue
    ns = np.arange(c, N+1, 21, dtype=np.int64)
    size = len(ns)
    r3 = np.zeros(size, dtype=np.int32)
    rf = np.zeros_like(r3)
    byres = {}
    for w in range(isqrt(20*int(ns[-1])+2)+1):
        offset, rem = divmod(20*c+2-w*w, 420)
        if rem not in byres:
            byres[rem] = r2[rem::420].copy()
        i = max(0, -offset)
        vals = byres[rem][i+offset:size+offset]
        r3[i:] += vals
        if w % 5 == 0:
            rf[i:] += vals
    w0 = r2[20*ns+2]
    r3 = 2*r3.astype(np.int64)-w0
    rf = 2*rf.astype(np.int64)-w0
    assert np.all(r3 > 0) and np.all(3*rf <= r3)
    assert np.all((r3-rf) % 4 == 0)
    num = r3-5*rf
    for n in ns[sf[ns] & (num == r3)]:
        t = 20*int(n)+2
        cert = []
        for w in range(isqrt(t)//5+1):
            factors = factorint(t-25*w*w)
            q, e = next((q,e) for q,e in factors.items() if q%4 == 3 and e%2)
            cert.append((w, int(q), e))
        print("EQUALITY n,t and full (w, blocking prime, valuation):", int(n), t, cert)
    for j, (lo, hi) in enumerate(zip(cuts, cuts[1:])):
        I = np.flatnonzero(sf[ns] & (lo < ns) & (ns <= hi))
        if not len(I):
            continue
        st = stats[j]
        st["count"] += len(I)
        st["negative_d"] += int(np.count_nonzero(num[I] > 0))
        st["zero_d"] += int(np.count_nonzero(num[I] == 0))
        low = int(rf[I].min())
        st["min_rf"] = low if st["min_rf"] is None else min(low, st["min_rf"])
        bucket = (65536*num[I])//r3[I]
        J = I[bucket == bucket.max()]
        i = max(J, key=lambda k: (Fraction(int(num[k]), int(r3[k])), -int(ns[k])))
        assert np.all(num[I]*r3[i] <= num[i]*r3[I])
        z, f = int(r3[i]), int(rf[i])
        assert z % 12 == 0
        record = (Fraction(z-5*f, z), -int(ns[i]), f, (z-f)//4, z//12)
        if st["best"] is None or record > st["best"]:
            st["best"] = record

def reduced_class_number(t):
    # Discriminant -4t is fundamental. B=2b; reduced forms satisfy
    # 0 <= 2b <= A <= C. Count both signs except on the boundary.
    count = 0
    bs = np.arange(isqrt(4*t//3)//2+1, dtype=np.int64)
    products = t + bs*bs
    for A in range(1, isqrt(4*t//3)+1):
        maxb = A//2+1
        ac = products[:maxb]
        good = (ac >= A*A) & (ac % A == 0)
        boundary = (bs[:maxb] == 0) | (2*bs[:maxb] == A) | (ac == A*A)
        count += 2*int(good.sum()) - int(np.count_nonzero(good & boundary))
    return count

print("lo_exclusive hi_inclusive count negative_d zero_d min_rf max(-4d/r3) n rf rg h d")
for lo, hi, st in zip(cuts, cuts[1:], stats):
    score, negn, f, g, h = st["best"]
    n = -negn
    t = 20*n+2
    assert reduced_class_number(t) == h and 5*f == 12*h+4*(f-g)
    print(lo, hi, st["count"], st["negative_d"], st["zero_d"], st["min_rf"],
          score, n, f, g, h, f-g)
```
