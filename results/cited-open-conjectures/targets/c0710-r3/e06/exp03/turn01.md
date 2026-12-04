```python
from math import gcd, isqrt
from bisect import bisect_left, bisect_right
from collections import Counter
import numpy as np
from sympy import factorint

targets = [(222, 11), (100, 7), (57, 5)]
H = 221
size = 2*H + 1
full = (1 << size) - 1
mods = (64, 63, 65, 11, 17, 19, 23, 29, 31)
tables = []
for m in mods:
    qr = {j*j % m for j in range(m)}
    repeat = sum(1 << j for j in range(0, size, m))
    tab = []
    for a in range(m):
        for q in range(m):
            block = sum(1 << j for j in range(m) if (a + (j-H)*q) % m in qr)
            tab.append((block * repeat) & full)
    tables.append((m, tab))

pairs = [(u, v) for u in range(2, 513) for v in range(1, u) if gcd(u, v) == 1]
U, V = np.array(pairs, dtype=np.int64).T.copy()
base, twice = U*U - V*V, 2*U*V
Ds = {d: d*base for d in range(1, 12)}
squares = {d: D*D for d, D in Ds.items()}
assert (11*512**2 + 2*221*512**2 + 2)**2 < 2**63
raw, distinct = Counter(), Counter()
seen, best = {}, {}

for w in range(2, H+1):
    for d in range(1, min(11, w//2)+1):
        h = w-d
        active = [(i, N) for i, (N, cap) in enumerate(targets) if d <= cap and w < N]
        flags = sum(1 << i for i, N in active)
        D = Ds[d]
        B = h*twice
        n = squares[d] + B*B
        r = np.rint(np.sqrt(n)).astype(np.int64)
        # Exact two-sided check: no integer square can be missed by rounding.
        assert np.all((r-1)**2 < n) and np.all(n < (r+1)**2)
        z = B+r
        take = (r*r == n) & (V*z > U*D)
        cols = [arr[take].tolist() for arr in (U, V, D, z)]
        for i, N in active:
            raw[N, "triple" if h == d else "rectangle"] += len(cols[0])
        for u, v, den, num in zip(*cols):
            g = gcd(den, num)
            P, R = num//g, den//g
            x = d*(P*v - R*u)
            A, q = x*x, 4*d*P*R*u*v
            assert x > 0 and all(isqrt(A+j*q)**2 == A+j*q for j in (d, h, w))
            g = gcd(A, q)
            key = (q//g, A//g)
            old = seen.get(key, 0)
            todo = flags & ~old
            if not todo:
                continue
            # Increasing w: the first seed at this anchored slope permits
            # every placement that any later seed at this slope permits.
            seen[key] = old | flags
            Ns = [N for i, N in active if todo & (1 << i)]
            M = max(Ns)
            lo = H + max(w+1-M, -(A//q))
            hi = H + M-1
            mask = (1 << (hi+1)) - (1 << lo)
            for mod, tab in tables:
                mask &= tab[(A % mod)*mod + q % mod]
            hits = []
            while mask:
                bit = mask & -mask
                j = bit.bit_length()-1-H
                value = A+j*q
                if isqrt(value)**2 == value:
                    hits.append(j)
                mask ^= bit
            s, t = key
            benchmark_family = s == 24 and isqrt(t)**2 == t and gcd(t, 6) == 1
            for N in Ns:
                distinct[N] += 1
                left = bisect_left(hits, w+1-N)
                right = bisect_right(hits, 0)
                # A maximizing containing window can start at its first hit.
                count, start = max(
                    (bisect_right(hits, j+N-1)-i, j)
                    for i in range(left, right) for j in (hits[i],)
                )
                for kind in (("all",) if benchmark_family else ("all", "nonbenchmark")):
                    label = (N, kind)
                    if count > best.get(label, (0,))[0]:
                        best[label] = (count, start, A, q, d, h, u, v)

print("coprime parameter pairs:", len(pairs))
for N, cap in targets:
    bench = sum(isqrt(1+24*j)**2 == 1+24*j for j in range(N))
    print("N", N, "benchmark", bench, "accepted triple/rectangle parameter tuples",
          raw[N, "triple"], raw[N, "rectangle"], "distinct anchored slopes", distinct[N])
    for kind in ("all", "nonbenchmark"):
        count, start, A, q, d, h, u, v = best[N, kind]
        common = gcd(A, q)
        f = 1
        for p, e in factorint(common).items():
            f *= int(p)**(int(e)//2)
        a, step = (A+start*q)//(f*f), q//(f*f)
        cert = [(j, isqrt(a+j*step)) for j in range(N)
                if a+j*step >= 0 and isqrt(a+j*step)**2 == a+j*step]
        assert len(cert) == count
        print(kind, "count", count, "(d,h,u,v,start)", (d,h,u,v,start),
              "(a,q)", (a,step), "(index,root)", cert)
```
