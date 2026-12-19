```python
from math import factorial, prod
from fractions import Fraction
from itertools import combinations
import numpy as np
from sympy import Matrix

def moment(n):
    p = np.array([1], dtype=object)
    for h in range(1, n + 1):
        p = np.convolve(p, np.array([h, n + 1 - h], dtype=object))
    return p

c = [moment(n) for n in range(99)]
at2 = [prod(h + 2*(n + 1 - h) for h in range(1, n + 1)) for n in range(99)]
totals = [0, 0, 0]
print("r N S | positive zero negative | strictly rising to midpoint | "
      "k maximizing cancellation, floor(1000 * negative magnitude / net)", flush=True)

for r in (7, 9, 11):
    full = (1 << r) - 1
    # F[mask] uses the selected rows in increasing order and the first m columns.
    F = {0: np.array([1], dtype=object)}
    for mask in range(1, full):
        j = mask.bit_count() - 1
        left, sign, p = mask, 1, 0
        while left:
            i = left.bit_length() - 1
            bit = 1 << i
            p = p + sign * np.convolve(F[mask ^ bit], c[i + j])
            left ^= bit
            sign = -sign
        F[mask] = p

    q = [(-1)**(i + r - 1) * F[full ^ (1 << i)] for i in range(r)]
    for j in range(r - 1):
        assert not np.any(sum(np.convolve(q[i], c[i+j]) for i in range(r)))

    for N in (2*r, 3*r, 5*r, 8*r):
        J = (*range(r - 1), N)
        S = (r - 1)**2 + N
        terms = [np.convolve(q[i], c[N+i]) for i in range(r)]
        d = sum(terms).tolist()
        assert len(d) == S + 1 and d == d[::-1]
        assert d[0] == prod(factorial(j) for j in J) * prod(y-x for x,y in combinations(J, 2))
        assert sum(v << k for k,v in enumerate(d)) == Matrix(
            [[at2[i+j] for j in J] for i in range(r)]
        ).det(method="bareiss")

        counts = [sum(v > 0 for v in d), d.count(0), sum(v < 0 for v in d)]
        totals = [a+b for a,b in zip(totals, counts)]
        half = range(S//2 + 1)
        rising = all(d[k-1] < d[k] for k in half if k)
        if min(d) > 0:
            cancel = [Fraction(sum(max(0, -p[k]) for p in terms), d[k]) for k in half]
            k = max(half, key=cancel.__getitem__)
            detail = (k, (1000*cancel[k]) // 1)
        else:
            detail = "not applicable"
        print(r, N, S, "|", *counts, "|", rising, "|", detail, flush=True)
        for k in half:
            if d[k] < 0:
                print("COUNTEREXAMPLE: I =", tuple(range(r)), "J =", J,
                      "exponents (a,b) =", (S-k,k), "coefficient =", d[k], flush=True)
                break
        if (r,N) == (7,14):
            print("Example: [a^38 b^12] =", d[12], flush=True)

print("Total positive, zero, negative:", *totals)
```
