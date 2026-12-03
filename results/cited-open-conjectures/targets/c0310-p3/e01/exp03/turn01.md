```python
from functools import cache
from itertools import product
from math import comb, prod

def det(A):
    A = [row[:] for row in A]
    r = len(A)
    sign, prev = 1, 1
    for k in range(r - 1):
        p = next((i for i in range(k, r) if A[i][k]), None)
        if p is None:
            return 0
        if p != k:
            A[k], A[p] = A[p], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, r):
            t = A[i][k]
            for j in range(k + 1, r):
                A[i][j] = (pivot * A[i][j] - t * A[k][j]) // prev
        prev = pivot
    return sign * A[-1][-1]

@cache
def moment(n, z):
    mid = (n + 1) // 2 if n % 2 else 1
    return mid * prod(h * (n + 1 - h) + (2*h - n - 1)**2 * z
                      for h in range(1, n//2 + 1))

def interpolate(values):
    # Newton coefficients at 0,1,... in the falling-factorial basis.
    coeff, fact = [], 1
    for k in range(len(values)):
        q, rem = divmod(values[0], fact)
        assert rem == 0
        coeff.append(q)
        values = [b - a for a, b in zip(values, values[1:])]
        fact *= k + 1
    g = [coeff[-1]]
    for k in reversed(range(len(coeff) - 1)):
        g = [coeff[k] - k*g[0]] + [g[j-1] - k*g[j] for j in range(1, len(g))] + [g[-1]]
    return g

def floor_log_ratio(x, y):
    e = len(str(x)) - len(str(y))
    return e - int(x * 10**max(-e, 0) < y * 10**max(e, 0))

def test(m, d, s):
    I = [2*d*i + e for i in range(m) for e in (0, 1)]
    J = [i + s for i in I]
    S = sum(I) + sum(J)
    K = S // 2
    assert 2*K == S
    indices = [[i+j for j in J] for i in I]
    g = interpolate([det([[moment(n, z) for n in row] for row in indices])
                     for z in range(K + 1)])
    B = [[prod(range(1, 2*d*(i+j)+s+1, 2))**2 for j in range(m)] for i in range(m)]
    assert g[K] == -det(B)**2 < 0
    assert sum(c << (S-2*l) for l, c in enumerate(g)) == det(
        [[(n+1)**n for n in row] for row in indices])
    terms = [c * comb(S-2*l, K-l) for l, c in enumerate(g)]
    C = sum(terms)
    if m == 1:
        assert g == [2, 4, -1] and C == 19
    neg_mass = -sum(t for t in terms if t < 0)
    print(f"{m=} {d=} {s=} {K=} negative_g={sum(c<0 for c in g)} "
          f"floor_log10_absC_over_negative_mass={floor_log_ratio(abs(C), neg_mass) if C else None} "
          f"C={C}", flush=True)

test(1, 2, 1)
for case in product((3, 5, 7), (2, 3), (1, 3)):
    test(*case)
```
