```python
from fractions import Fraction
from math import comb, factorial
import numpy as np

def det(A):
    A = [r[:] for r in A]
    n, sign, prev = len(A), 1, 1
    for i in range(n - 1):
        p = next((p for p in range(i, n) if A[p][i]), None)
        if p is None:
            return 0
        if p != i:
            A[i], A[p] = A[p], A[i]
            sign = -sign
        pivot = A[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                A[j][k] = (pivot*A[j][k] - A[j][i]*A[i][k]) // prev
        prev = pivot
    return sign*A[-1][-1]

def G(w, m, t):
    a = [w+14, w+12, w+10, w+8, w+6] + [7]*(m+1)
    b = [14, 12, 10, 8, 6] + [6]*(m+1)
    def entry(i, j):
        q = a[i] - b[j]
        k = q - i + j
        return 0 if k < 0 else comb(t-1+q, k)
    return det([[entry(i, j) for j in range(len(b))] for i in range(len(a))])

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

def linear(values):
    return sum(Fraction((-1)**(k-1)*v, k)
               for k, v in enumerate(differences(values)) if k)

def scaled_coefficients(values):
    d = len(values)-1
    scale = factorial(d)
    result, basis = [0]*(d+1), [1]
    for k, v in enumerate(differences(values)):
        for j, c in enumerate(basis):
            result[j] += v*(scale//factorial(k))*c
        basis = [a-k*b for a, b in zip([0]+basis, basis+[0])]
    return result

def direct_shifted_counts(w, d):
    mu = (14, 11, 8, 5, 2, 0, 0)
    dims = (w+1,)*5 + (3, 2)
    offsets = np.indices(dims, sparse=True)
    parts = [a+x for a, x in zip(mu, offsets)]
    valid = np.ones(dims, dtype=bool)
    for a, b in zip(parts, parts[1:]):
        valid &= (a > b) | (b == 0)
    # Threshold ideals are strict partitions between mu and lambda.
    chains = np.zeros(dims, dtype=object)
    chains[(0,)*7] = 1
    out = [0]
    for _ in range(d):
        for i in range(7):
            chains = chains.cumsum(axis=i)
        chains[~valid] = 0
        out.append(chains[(-1,)*7])
    return out

for w in (5, 4, 6, 7, 8, 10, 12, 16, 20, 32):
    d = 5*w+3
    g1, g2 = ([G(w, m, t) for t in range(d+1)] for m in (1, 2))
    f = [(t+2)*a-2*b for t, (a, b) in enumerate(zip(g1, g2))]
    a, b = linear(g1), linear(g2)
    c = scaled_coefficients(f)
    assert c[0] == 0 and Fraction(c[1], factorial(d)) == 2*(a-b)
    assert b/a == Fraction(7, w+15)
    assert 2*(a-b) == Fraction(2, 7*comb(w+15, 7))
    if w in (4, 5):
        assert f == direct_shifted_counts(w, d)
    print(f"w={w}: G1'={a}, G2'={b}, [t]F={2*(a-b)}, "
          f"positive degrees={sum(x>0 for x in c[1:])}/{d}, F(2)={f[2]}")
```
