```python
from functools import cache
from itertools import combinations
from math import factorial, prod
import numpy as np

def entry(n):
    p = np.array([1], dtype=object)
    for h in range(1, n + 1):
        p = np.convolve(p, np.array([h, n + 1 - h], dtype=object))
    return p

f = [entry(n) for n in range(40)]

def expand(I, J):
    if len(I) == 1:
        return f[I[0] + J[0]]
    p = np.zeros(1 + sum(I) + sum(J), dtype=object)
    for h, i in enumerate(I):
        cofactor = prefix(I[:h] + I[h+1:], J[:-1])
        term = np.convolve(cofactor, f[i + J[-1]])
        if (h + len(I) - 1) % 2:
            p -= term
        else:
            p += term
    return p

prefix = cache(expand)

for r in (3, 4):
    I = tuple(range(r))
    for d in (0, 3, 12):
        minors = adjacent = coefficients = negatives = zeros = 0
        increasing_to_middle = 0
        least_interior = first_negative = None
        for tail in combinations(range(1, 25), r - 1):
            J = (d,) + tuple(d + j for j in tail)
            gaps = [y - x > 1 for x, y in zip(J, J[1:])]
            if sum(gaps) < 2:
                continue
            p = expand(I, J).tolist()
            D = sum(I) + sum(J)
            assert len(p) == D + 1 and p == p[::-1]
            assert p[0] == (prod(factorial(j) for j in J) *
                            prod(y - x for x, y in combinations(J, 2)))
            if r == 3 and J == (0, 2, 4):
                print("sample I,J,coefficients in ascending degree:", I, J, p)
            minors += 1
            adjacent += any(x and y for x, y in zip(gaps, gaps[1:]))
            coefficients += len(p)
            increasing_to_middle += all(p[k-1] < p[k] for k in range(1, D//2 + 1))
            for k, v in enumerate(p):
                negatives += v < 0
                zeros += v == 0
                if v < 0 and first_negative is None:
                    first_negative = (I, J, D, k, v)
                if 2 <= k <= D//2 and (least_interior is None or v < least_interior[-1]):
                    least_interior = (I, J, D, k, v)
        print(f"{r=} {d=} {minors=} {adjacent=} {coefficients=} {negatives=} {zeros=} "
              f"{increasing_to_middle=}\n  {least_interior=}\n  {first_negative=}", flush=True)
        prefix.cache_clear()
```
