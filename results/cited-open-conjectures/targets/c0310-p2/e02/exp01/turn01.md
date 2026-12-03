```python
from functools import cache
from itertools import product
from math import comb, factorial, prod
from fractions import Fraction

def det(rows):
    a = [row[:] for row in rows]
    n = len(a)
    sign, prev = 1, 1
    for i in range(n - 1):
        p = next((p for p in range(i, n) if a[p][i]), None)
        if p is None:
            return 0
        if p != i:
            a[i], a[p] = a[p], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, n):
            row, col = a[j], a[j][i]
            for k in range(i + 1, n):
                row[k] = (pivot * row[k] - col * a[i][k]) // prev
        prev = pivot
    return sign * a[-1][-1]

def interpolate(values):
    # Newton forward differences at consecutive integers, then monomial basis.
    newton, diff = [], values[:]
    for i in range(len(values)):
        c, rem = divmod(diff[0], factorial(i))
        assert not rem
        newton.append(c)
        diff = [y - x for x, y in zip(diff, diff[1:])]
    p = [newton[-1]]
    for i in range(len(newton) - 2, -1, -1):
        p = ([newton[i] - i*p[0]]
             + [p[j-1] - i*p[j] for j in range(1, len(p))]
             + [p[-1]])
    return p

@cache
def paired(n, q):
    N = n + 1
    single = N // 2 if n % 2 else 1
    return single * prod(h*(N-h) + (N-2*h)**2*q
                         for h in range(1, n//2 + 1))

@cache
def original(n, t):
    return prod(h*t + n+1-h for h in range(1, n+1))

def minor(I, J, f, x):
    return det([[f(i+j, x) for j in J] for i in I])

def run():
    for r in (6, 10, 14, 18):
        I = tuple(range(r))
        distinct = positions = rising = 0
        worst = None
        for u, v in product((0, 1, 3), repeat=2):
            J = tuple(1+l + 2*u*(l >= r//3) + 2*v*(l >= 2*r//3)
                      for l in I)
            D = sum(I) + sum(J)
            d = D // 2
            assert D == 2*d
            gamma = interpolate([minor(I, J, paired, q) for q in range(d+1)])
            assert gamma[d] < 0
            assert (-1)**d * gamma[d] == minor(I, J, original, -1)
            half = [None]*(d+1)
            for k in range(d, -1, -1):
                half[k] = sum(gamma[h]*comb(D-2*h, k-h) for h in range(k+1))
                if half[k] < 0:
                    direct = interpolate([minor(I, J, original, t)
                                          for t in range(D+1)])
                    assert direct[k] == half[k]
                    print("COUNTEREXAMPLE", "r,u,v,D,k", (r,u,v,D,k),
                          "I", I, "J", J, "coefficient", direct[k], flush=True)
                    return
            full = half + half[-2::-1]
            assert sum(full) == minor(I, J, original, 1)
            assert half[0] == (prod(factorial(j) for j in J)
                               * prod(y-x for i,x in enumerate(J) for y in J[i+1:]))
            distinct += sum(c > 0 for c in half)
            positions += sum(c > 0 for c in full)
            rising += all(x < y for x,y in zip(half, half[1:]))
            other = half[d] - gamma[d]
            ratio = Fraction(other, -gamma[d])
            if worst is None or ratio < worst[0]:
                worst = ratio, u, v, d, gamma[d], half[d]
            if (r,u,v) == (6,0,0):
                print("example", "I", I, "J", J, "k", d, "top gamma", gamma[d],
                      "other signed central contributions", other,
                      "actual central coefficient", half[d], flush=True)
        ratio,u,v,d,top,center = worst
        print("r", r, "minors", 9, "strictly positive through center", distinct,
              "strictly positive positions including mirrors", positions,
              "strictly increasing to center", rising,
              "smallest other/abs(top) at (u,v,k)", (u,v,d),
              "floor(log10(other/abs(top)))",
              len(str(ratio.numerator // ratio.denominator))-1, flush=True)

run()
```
