```python
from math import prod
import numpy as np
from sympy import Matrix

N = 16
zero = np.array([0] * N, dtype=object)
one = zero.copy()
one[0] = 1

def mul(a, b):
    c = np.convolve(a, b)
    c[:N-1] += c[N:]
    return c[:N]

def dot(a, b):
    return sum((mul(x, y) for x, y in zip(a, b, strict=True)), zero)

def berkowitz(A):
    p = [one]  # Descending characteristic coefficients of the trailing block.
    for h in reversed(range(len(A))):
        row = A[h][h+1:]
        col = [a[h] for a in A[h+1:]]
        block = [a[h+1:] for a in A[h+1:]]
        q = [one, -A[h][h]]
        for k in range(len(row)):
            q.append(-dot(row, col))
            if k + 1 < len(row):
                col = [dot(a, col) for a in block]
        p = [
            sum((mul(q[d-j], p[j]) for j in range(min(d+1, len(p)))), zero)
            for d in range(len(q))
        ]
    return (-1)**len(A) * p[-1]

def moment(n, v):
    p = one.copy()
    for h in range(1, n+1):
        p = (h*v)*p + (n+1-h)*np.roll(p, 1)
    return p

def scalar_det(I, J, v, z, modulus=None):
    vals = [prod(h*v + (n+1-h)*z for h in range(1, n+1))
            for n in range(I[-1]+J[-1]+1)]
    if modulus:
        vals = [x % modulus for x in vals]
    d = int(Matrix([[vals[i+j] for j in J] for i in I]).det(method="bareiss"))
    return d % modulus if modulus else d

for m in (6, 8, 10):
    I = list(range(2*m))
    J = list(range(0, 2*m, 2)) + list(range(2*m+1, 4*m, 2))
    D = sum(I) + sum(J)
    for v in (1, 2, 4):
        C = [moment(n, v) for n in range(I[-1]+J[-1]+1)]
        R = list(map(int, berkowitz([[C[i+j] for j in J] for i in I])))
        total = sum(R)
        alt = sum(R[::2]) - sum(R[1::2])
        assert total == scalar_det(I, J, v, 1) and total > 0
        assert alt == scalar_det(I, J, v, -1)
        # 4 has order 16 modulo 65537: check the residue ordering independently.
        assert sum(x * 4**l for l, x in enumerate(R)) % 65537 == scalar_det(I, J, v, 4, 65537)
        if v == 1:
            assert all(R[l] == R[(D-l) % N] for l in range(N))
            assert (-1)**(m*(m-1)//2) * alt > 0
        lo, hi = min(R), max(R)
        print("m,v,D:", (m, v, D), "positive:", sum(x > 0 for x in R),
              "negative classes:", [l for l, x in enumerate(R) if x < 0],
              "min classes:", [l for l, x in enumerate(R) if x == lo],
              "floor(10^6 * min/mean), floor(10^6 * max/mean):",
              (16_000_000*lo//total, 16_000_000*hi//total), flush=True)
        if (m, v) == (6, 1) or lo < 0:
            print("exact minimum:", lo, flush=True)
```
