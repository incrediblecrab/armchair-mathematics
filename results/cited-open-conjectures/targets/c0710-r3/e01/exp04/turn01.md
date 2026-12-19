```python
from collections import Counter
from itertools import islice
from math import gcd, isqrt, prod
import numpy as np
from sympy import primerange

def primes_for(r):
    m = 1 << r
    k = m - 1
    X = m*m*r*r
    while True:
        for j in range(k):
            lo = X + (j*X + k-1)//k
            hi = X + ((j+1)*X + k-1)//k
            ps = tuple(map(int, islice(primerange(lo, hi), k)))
            if len(ps) == k:
                return X, j, ps
        X *= 2

def benchmark(N):
    s = isqrt(1 + 24*(N-1))
    return (s+5)//6 + (s+1)//6

filters = []
for p in map(int, primerange(2, 300)):
    qr = np.zeros(p, dtype=bool)
    qr[(np.arange(p)**2) % p] = True
    filters.append((p, qr))

def square_indices(x, y, q, W):
    a = x*x
    assert 0 < x < y and y*y == a + W*q and gcd(x, q) == 1
    ns = np.arange(1, W, dtype=np.int64)
    for p, qr in filters:
        if len(ns) <= 5:
            break
        ns = ns[qr[((a % p) + (q % p)*(ns % p)) % p]]
    hits = [0]
    for n in map(int, ns):
        t = a + n*q
        if isqrt(t)**2 == t:
            hits.append(n)
    hits.append(W)
    if W <= 100:
        assert hits == [n for n in range(W+1) if isqrt(a+n*q)**2 == a+n*q]
    return hits

for r in range(3, 11):
    m = 1 << r
    c = m-1
    h = m//2
    b = h*(3*h-1)//2
    d = (b-1)//c
    d -= 1 - d%2
    W = c*d
    N = W+1
    B = benchmark(N)
    assert 6 <= N <= b and d > 0 and W < b <= c*(d+2) and B < m
    X, j, ps = primes_for(r)
    q = prod(ps)
    rows = range(1, m) if r <= 8 else (1,)
    hist = Counter()
    unexpected = []
    for w in rows:
        A = prod(p for v,p in enumerate(ps, 1) if (w & v).bit_count()%2 == 0)
        D = q//A
        x, y = (d*D-c*A)//2, (d*D+c*A)//2
        hits = square_indices(x, y, q, W)
        hist[len(hits)] += 1
        if w == 1:
            first = hits
        if len(hits) > 2 and len(unexpected) < 3:
            unexpected.append((w, hits))
        if len(hits) > B:
            print("COUNTEREXAMPLE:", r, X, j, w, N, B, hits, flush=True)
    print(f"r={r} X={X} bin={j} primes={ps[0]}..{ps[-1]} "
          f"N={N} benchmark={B} count_hist={dict(sorted(hist.items()))} "
          f"w1_indices={first} extra_examples={unexpected}", flush=True)
```
