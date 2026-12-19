```python
from math import comb, isqrt
import sympy as sp

S = 10**40
eps = sp.Rational(1, 10**20)

def gap_interval(d, k, r):
    h, t = 2**d, k-r
    a, b, c = k-1, k-1+h, t+d
    # Edge multiplicities in the entire bridged graph.
    edges = [(t*(t-1), b, b), (r*(r-1), a, a), (2*t*r, a, b),
             (2*t*(h-1), b, c), (2*t, b, c+1),
             (2*d, c, c+1), (d*(h-2), c, c), (1, c+1, c+1)]
    lo = hi = 0
    for m, i, j in edges:
        p = isqrt(S*S // (i*j))
        lo += m*p
        hi += m*(p + int(p*p*i*j != S*S))

    # Integer equitable quotient of B-P, in clique cells then cube layers.
    Q = sp.zeros(d+3)
    Q[0, 0], Q[0, 1] = t-1, r
    Q[1, 0], Q[1, 1] = t, r-1
    for i in range(d+1):
        u = 2+i
        Q[0, u], Q[u, 0] = comb(d, i), t
        if i:
            Q[u, u-1] = i
        if i < d:
            Q[u, u+1] = d-i
    Q[2, 2] = -1
    if r == 0:
        Q.row_del(1)
        Q.col_del(1)
    poly = Q.charpoly().as_poly()
    roots = poly.intervals(eps=eps)
    assert sum(mult for _, mult in roots) == Q.rows
    (left, right), _ = roots[-1]
    return sp.Rational(lo, S)-1-right, sp.Rational(hi, S)-1-left

def outward(I, den=10**12):
    return int(sp.floor(I[0]*den)), int(sp.ceiling(I[1]*den)), den

cases = {}
for d in range(2, 7):
    for k in (3, 10, 80, 1000, 10**6):
        for r in sorted({0, 1, 2, k//2, k-1}):
            cases[d, k, r] = gap_interval(d, k, r)

best = min(cases, key=lambda x: cases[x][1])
print("cases, certified positive:", len(cases), sum(I[0] > 0 for I in cases.values()))
print("least gap (d,k,k-t), outward enclosure (lower,upper,denominator):",
      best, outward(cases[best]))
print("minimum separated from every other interval:",
      all(cases[best][1] < I[0] for x, I in cases.items() if x != best))
for d, r in [(2, 0), (2, 1), (2, 2), (3, 0), (4, 0)]:
    k = 10**6
    print("scaled gap (k+2^d)*G:", (d, k, r),
          outward(tuple((k+2**d)*v for v in cases[d, k, r]), 10**6))
```
