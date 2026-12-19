```python
from bisect import bisect_left
from collections import Counter
from math import isqrt
from sympy import primerange

K = 256
primes = list(primerange(2, 2000))
assert len(primes) >= K

def length(k):
    b = 3*k - (2 if k % 2 else 1)
    return (b*b - 1) // 24  # B(k)-1 terms, so the last index is one less

benchmark = [i for i in range(length(K))
             if isqrt(1 + 24*i)**2 == 1 + 24*i]

q = 24
rows = []
tests = 0
for k in range(3, K + 1):
    q *= primes[k - 1]
    n = length(k)
    if n < 6:
        continue
    base = bisect_left(benchmark, n)
    assert base == k - 1
    hits = []
    for i, v in enumerate(range(1, 1 + n*q, q)):
        r = isqrt(v)
        if r*r == v:
            hits.append((i, r))
    tests += n
    c = len(hits)
    rows.append((k, n, c, k - c))
    if c >= k:
        print("WIN: k,N,q,a,benchmark,(index,root) =", k, n, q, 1, base, hits)
    elif c > 1:
        print("noninitial hits: k,N,count,deficit,(index,root) =",
              k, n, c, k-c, hits[1:])

print("k range, total exact square tests:", (rows[0][0], rows[-1][0]), tests)
print("histogram {hit count: number of parameters}:", dict(sorted(Counter(r[2] for r in rows).items())))
d = min(r[3] for r in rows)
print("closest rows (k,N,count,deficit):", [r for r in rows if r[3] == d])
print("selected rows:", [r for r in rows if r[0] in (5, 6, 12, 13, 16, 32, 64, 128, 256)])
```
