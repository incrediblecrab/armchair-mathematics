```python
from collections import Counter
from fractions import Fraction as F
from math import gcd, prod

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for tail in partitions(n - k, k):
            yield (k,) + tail

def unitary_order(n, q):
    return q**(n*(n-1)//2) * prod(q**i - (-1)**i for i in range(1, n+1))

def partition_series(q, d):
    A, B = [F(0)]*(d+1), [F(0)]*(d+1)
    for n in range(d+1):
        for p in partitions(n, n):
            s = sum(sum(k >= i for k in p)**2 for i in range(1, n+1))
            c = q**s * prod(1 - F(1, (-q)**i)
                            for m in Counter(p).values() for i in range(1, m+1))
            w = F(1) / c
            A[n] += w
            if 1 not in p:
                B[n] += w
        assert A[n] * unitary_order(n, q) == q**(n*(n-1))
    return A, B

def determinant_row(A, B, r, d):
    R = []
    for n in range(d+1):
        R.append(B[n] - sum(A[i]*R[n-i] for i in range(1, n+1)))
    # Start with T, retaining all determinant residues modulo r.
    P = [[F(1)] + [F(0)]*(r-1)] + [[F(1, r)]*r for _ in range(d)]
    for k in range(r):
        N = [[F(0)]*r for _ in range(d+1)]
        for n, row in enumerate(P):
            for j in range(d-n+1):
                if R[j]:
                    for h, v in enumerate(row):
                        N[n+j][(h+k*j) % r] += v*R[j]
        P = N
    return P[d]

target = F(89, 325)
results = []
for q in (3, 4, 5, 7, 8):
    d = r = q + 1
    A, B = partition_series(q, d)
    assert determinant_row(A, A, r, d) == [F(1, r)]*r
    row = determinant_row(A, B, r, d)
    coefficient = row[0]
    delta = r * coefficient
    order = unitary_order(d, q) // (r * gcd(d, r))
    D = order * delta
    assert D.denominator == 1 and 0 <= D <= order
    results.append((delta, q))
    print(f"q={q} d={d} coefficient={coefficient} delta={delta} (~{float(delta):.9f})")
    print(f"|PSU|={order} D={D} 325D-89|PSU|={325*D-89*order}")
    print(f"full_unitary_delta={sum(row)} determinant_correction={delta-sum(row)}")
best, q = min(results)
print(f"minimum at q={q}: {best}; exact margin over target={best-target}")
```
