```python
from fractions import Fraction
from functools import cache
from math import gcd, prod

def columns(m, h):
    return [2*j for j in range(m)] + [2*h + 2*j + 1 for j in range(m)]

def bareiss(A):
    A = [row[:] for row in A]
    n = len(A)
    sign, prev = 1, 1
    for k in range(n-1):
        p = next((i for i in range(k, n) if A[i][k]), None)
        if p is None:
            return 0
        if p != k:
            A[k], A[p] = A[p], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k+1, n):
            v = A[i][k]
            for j in range(k+1, n):
                q, rem = divmod(pivot*A[i][j] - v*A[k][j], prev)
                assert rem == 0
                A[i][j] = q
            A[i][k] = 0
        prev = pivot
    return sign*A[-1][-1]

@cache
def c(n, t):
    return prod(j + (n+1-j)*t for j in range(1, n+1))

@cache
def gram(m, shift):
    return bareiss([[prod(range(1, 2*(i+j+shift), 2))**2
                     for j in range(m)] for i in range(m)])

def sweep(m, h):
    J = columns(m, h)
    dp, dm = (bareiss([[c(i+j, t) for j in J] for i in range(2*m)])
              for t in (1, -1))
    g0, g1 = gram(m, 0), gram(m, h+1)
    assert dp > 0 and min(g0, g1) > 0
    assert dm == (-1)**(m*(m-1)//2 + m*(h+1))*g0*g1
    return Fraction(abs(dm), dp), m, h, dp, dm

def sci_floor(x):
    p, q = x.as_integer_ratio()
    e = len(str(p)) - len(str(q))
    if p*10**max(-e, 0) < q*10**max(e, 0):
        e -= 1
    return (p*10**max(5-e, 0)//(q*10**max(e-5, 0)), e-5)

rows = []
for m in range(4, 11):
    group = [sweep(m, h) for h in range(m, 3*m+1)]
    rows.extend(group)
    best = max(group)
    print("m, maximizing h, lower 6-digit mantissa times 10^exponent,"
          " strictly decreasing in h:", m, best[2], sci_floor(best[0]),
          all(a[0] > b[0] for a, b in zip(group, group[1:])), flush=True)

rows.sort(reverse=True)
viol = [r for r in rows if r[0] > 1]
print("pairs, violations, equalities:", len(rows), len(viol),
      sum(r[0] == 1 for r in rows), flush=True)

def cyclic_det(m, h, L):
    zero = (0,)*L
    one = (1,) + zero[1:]

    def neg(a):
        return tuple(-x for x in a)

    def mul(a, b):
        v = [0]*L
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    v[(i+j) % L] += x*y
        return tuple(v)

    def dot(xs, ys):
        v = [0]*L
        for a, b in zip(xs, ys, strict=True):
            for i, z in enumerate(mul(a, b)):
                v[i] += z
        return tuple(v)

    @cache
    def moment(n):
        v = one
        for j in range(1, n+1):
            v = tuple(j*v[i] + (n+1-j)*v[i-1] for i in range(L))
        return v

    J = columns(m, h)
    N = 2*m
    A = [[moment(i+j) for j in J] for i in range(N)]
    # Berkowitz recursion on trailing principal submatrices.
    cp = [one]
    for k in reversed(range(N)):
        tail = range(k+1, N)
        row = A[k][k+1:]
        v = [A[i][k] for i in tail]
        b = [one, neg(A[k][k])]
        for power in range(len(row)):
            b.append(neg(dot(row, v)))
            if power+1 < len(row):
                v = [dot(A[i][k+1:], v) for i in tail]
        cp = [dot(b[i::-1][:len(cp)], cp[:i+1]) for i in range(len(b))]
    return cp[-1] if N % 2 == 0 else neg(cp[-1])

for ratio, m, h, dp, dm in rows[:max(3, len(viol))]:
    S = sum(range(2*m)) + sum(columns(m, h))
    print("selected m,h,S:", m, h, S, "D(1):", dp, "D(-1):", dm,
          "exact ratio:", ratio, flush=True)
    prev = None
    for L in (4, 8):
        v = cyclic_det(m, h, L)
        assert sum(v) == dp and sum(v[::2])-sum(v[1::2]) == dm
        assert all(v[i] == v[(S-i) % L] for i in range(L))
        if prev is not None:
            assert tuple(v[i]+v[i+L//2] for i in range(L//2)) == prev
        prev = v
        g = gcd(*v)
        print("L, common factor, residue vector divided by factor:",
              L, g, tuple(x//g for x in v), flush=True)
```
