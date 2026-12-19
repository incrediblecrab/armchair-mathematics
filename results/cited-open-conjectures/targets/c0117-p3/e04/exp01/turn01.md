```python
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod

@cache
def partitions(size, cap):
    if size == 0:
        return ((),)
    return tuple((k,) + tail
                 for k in range(1, min(size, cap) + 1)
                 for tail in partitions(size - k, k))

@cache
def Q(t, a):
    total = 0
    for mu in partitions(a, t - a):
        shape = (t - a,) + mu
        heights = [sum(w > j for w in shape) for j in range(shape[0])]
        hooks = prod(w - j + heights[j] - i - 1
                     for i, w in enumerate(shape) for j in range(w))
        f, rem = divmod(factorial(t), hooks)
        assert rem == 0
        total += f * f
    return total

def F(r, m, n):
    return sum(Q(m, a) * Q(n, r - a) for a in range(r + 1))

def products(r, u, v):
    m = 2*r + 1 + u
    n = m + v
    return F(r, m - 1, n + 1), F(r, m, n)

def differences(row):
    while row:
        yield row[0]
        row = [b - a for a, b in zip(row, row[1:])]

totals = [0, 0, 0]
print("r | positive zero negative | constant | minimum (i,j) | total degree")
for r in range(2, 15):
    k = 2*r - 2
    vdiff = []
    witness = None
    for u in range(k + 1):
        row = []
        for v in range(k - u + 1):
            A, B = products(r, u, v)
            row.append(Fraction(A - B, v + 1))
            if A < B and witness is None:
                m = 2*r + 1 + u
                witness = (m, m + v, 2*m + v - r, A, B, A - B)
        vdiff.append(list(differences(row)))

    c = {}
    for j in range(k + 1):
        col = [vdiff[u][j] for u in range(k - j + 1)]
        for i, value in enumerate(differences(col)):
            c[i, j] = value
    assert len(c) == comb(2*r, 2)

    # Reconstruct on the first omitted diagonal and at an off-triangle point.
    for u, v in [(u, k + 1 - u) for u in range(k + 2)] + [(k + 2, k + 3)]:
        predicted = sum(value * comb(u, i) * comb(v, j)
                        for (i, j), value in c.items() if i <= u and j <= v)
        A, B = products(r, u, v)
        assert predicted * (v + 1) == A - B
        if A < B and witness is None:
            m = 2*r + 1 + u
            witness = (m, m + v, 2*m + v - r, A, B, A - B)

    signs = [sum(x > 0 for x in c.values()), sum(x == 0 for x in c.values()),
             sum(x < 0 for x in c.values())]
    totals = [a + b for a, b in zip(totals, signs)]
    ij = min(c, key=lambda ij: (c[ij], ij))
    print(r, "|", *signs, "|", c[0, 0], "|", c[ij], ij, "|",
          max((i + j for (i, j), x in c.items() if x), default=-1))
    if r == 2:
        print("r=2 coefficients:", [(ij, str(c[ij])) for ij in sorted(c)])
    if witness is not None:
        print("NEGATIVE D (m,n,d,A,B,D):", witness)
print("Total positive, zero, negative:", *totals)
```
