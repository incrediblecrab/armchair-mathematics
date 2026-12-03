```python
from functools import cache
from itertools import permutations
from math import factorial, prod

import numpy as np
from sympy import Matrix

def f(n):
    p = [1]
    for h in range(1, n + 1):
        q = n + 1 - h
        p = ([h * p[0]]
             + [h * p[k] + q * p[k - 1] for k in range(1, len(p))]
             + [q * p[-1]])
    return np.array(p, dtype=object)

def scan(s):
    S = 4 * s + 12
    F = [f(s + j) for j in range(7)]

    @cache
    def pair(i, j):
        return np.convolve(F[i], F[j])

    D = np.zeros(S + 1, dtype=object)
    for perm in permutations(range(4)):
        inv = sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4))
        a, b, c, d = (i + perm[i] for i in range(4))
        term = np.convolve(pair(*sorted((a, b))), pair(*sorted((c, d))))
        if inv % 2:
            D -= term
        else:
            D += term
        if perm == (0, 1, 2, 3):
            diag = term

    endpoint = 12 * prod(factorial(s + j) for j in range(4))
    assert D[0] == endpoint and np.array_equal(D, D[::-1])
    at_one = [(n + 1)**n for n in range(s, s + 7)]
    assert sum(D) == Matrix(4, 4, lambda i, j: at_one[i + j]).det()

    mid = S // 2
    print("s, degree, counts (+,0,-):", s, S,
          tuple(sum(1 for x in D if (x > 0) - (x < 0) == sign)
                for sign in (1, 0, -1)))
    neg = next((k for k in range(mid + 1) if D[k] < 0), None)
    if neg is not None:
        print("counterexample (s,k,[t^k]D):", (s, neg, D[neg]))
    else:
        print("strictly increasing to midpoint:", all(D[k] < D[k+1] for k in range(mid)))
        if min(D) > 0:
            print("floor(diagonal coefficient / determinant coefficient) at edge and center:",
                  diag[0] // D[0], diag[mid] // D[mid])
        if s == 24:
            print("exact central coefficient:", D[mid])

for shift in (24, 48, 96, 192):
    scan(shift)
```
