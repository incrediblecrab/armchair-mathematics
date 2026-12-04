```python
from math import gcd, isqrt
from collections import Counter
from sympy import nextprime

K = 180
t, p = 2, 2
counts = Counter()
tests = 0

for k in range(1, K + 1):
    p = int(nextprime(p))
    t *= p
    if k < 13:
        continue

    r = 3*k - (2 if k % 2 else 1)
    N, rem = divmod(r*r - 1, 24)
    assert rem == 0
    benchmark = sum(gcd(x, 6) == 1 for x in range(1, isqrt(1 + 24*(N-1)) + 1))
    assert benchmark == k - 1

    roots = (t*t - 2*t - 1, 5*t*t + 4*t + 1, 7*t*t + 6*t + 1)
    a = roots[0]**2
    q = 4*t*(2*t + 1)*(t + 1)*(3*t + 1)
    assert gcd(a, q) == 1
    assert all(x*x == a + n*q for n, x in enumerate(roots))

    hits = list(enumerate(roots))
    v = a + 3*q
    for n in range(3, N):
        x = isqrt(v)
        if x*x == v:
            hits.append((n, x))
        v += q
    tests += N - 3
    counts[len(hits)] += 1

    if k == 13:
        print("first case:", dict(k=k, t=t, N=N, a=a, q=q, hits=hits, benchmark=benchmark))
    elif len(hits) > 3:
        print("additional hits:", k, N, hits[3:])
    if len(hits) > benchmark:
        print("COUNTEREXAMPLE:", dict(k=k, t=t, N=N, a=a, q=q, hits=hits, benchmark=benchmark))
        break

print("inclusive k range:", 13, k, "last N:", N)
print("exact isqrt tests beyond the forced three:", tests)
print("histogram {square count: number of parameters}:", dict(sorted(counts.items())))
```
