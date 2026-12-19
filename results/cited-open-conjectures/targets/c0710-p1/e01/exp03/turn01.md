```python
from collections import Counter
from math import isqrt
from sympy import sieve

q = 8
counts = Counter()
terms = 0
for r, p in enumerate(sieve.primerange(3, 2000), start=1):
    if r > 256:
        break
    q *= int(p)
    s = 3*r - (2 if r % 2 else 1)
    N = (s*s - 1) // 24
    if N < 6:
        continue

    # Benchmark roots are precisely the positive integers coprime to 6.
    b = isqrt(1 + 24*(N - 1))
    benchmark = b - b//2 - b//3 + b//6
    assert benchmark == r - 1

    hits = []
    for n, value in enumerate(range(1, 1 + N*q, q)):
        x = isqrt(value)
        if x*x == value:
            hits.append((n, x))
    C = len(hits)
    counts[C] += 1
    terms += N
    if C > 1 or r in (13, 64, 128, 256):
        print(f"r={r} N={N} p={p} C={C} benchmark={benchmark} hits={hits}")
    if C > benchmark:
        print(f"COUNTEREXAMPLE: N={N}, q={q}, a=1, (index,root)={hits}")

print("range=5..256; parameters:", sum(counts.values()), "terms:", terms,
      "histogram {C: number of parameters}:", dict(sorted(counts.items())))
```
