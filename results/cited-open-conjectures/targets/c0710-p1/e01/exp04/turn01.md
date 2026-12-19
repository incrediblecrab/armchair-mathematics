```python
from bisect import bisect_left
from collections import Counter
from math import gcd, isqrt
from sympy import primerange

def H(k):
    s = 3*k - 1 - (k % 2)
    return (s*s - 1) // 24

K = 160
benchmark = [n for n in range(H(K) + 1) if isqrt(24*n + 1)**2 == 24*n + 1]
M = 1
totals = Counter()
tested = 0

for k, p in enumerate(primerange(2, 2000), 1):
    if k > K:
        break
    M *= int(p)
    N = H(k)
    if N < 6:
        continue
    a = (-M*M + 2*M + 1)**2
    q = 4*M*(2*M + 1)*(M + 1)*(3*M + 1)
    roots = (abs(-M*M + 2*M + 1), 5*M*M + 4*M + 1, 7*M*M + 6*M + 1)
    assert gcd(a, q) == 1
    assert all(r*r == a + i*q for i, r in enumerate(roots))
    b = bisect_left(benchmark, N)
    assert b == k - 1 and benchmark[b] == N

    extra = []
    x = a + 3*q
    for n in range(3, N):
        r = isqrt(x)
        if r*r == x:
            extra.append((n, r))
        x += q
    count = 3 + len(extra)
    totals[count] += 1
    tested += N - 3
    if extra or k in (5, 13, 40, 80, K):
        print("k, N, count, benchmark, extra indices:", k, N, count, b,
              [n for n, r in extra])
    if count > b:
        print("COUNTEREXAMPLE:", dict(k=k, M=M, N=N, q=q, a=a,
                                     hits=list(enumerate(roots)) + extra,
                                     benchmark_indices=benchmark[:b]))
        break

print("Additional indices tested:", tested)
print("Histogram of exact counts:", sorted(totals.items()))
```
