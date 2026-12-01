```python
from functools import cache
from itertools import product
from math import comb, prod
import sympy as sp

q = sp.symbols("q")
Q = sp.Poly(q, q, domain=sp.ZZ)
one, zero = Q**0, 0*Q

@cache
def gaussian(n, j):
    if j == 0 or j == n:
        return one
    return gaussian(n-1, j-1) + Q**j * gaussian(n-1, j)

@cache
def count(u, v):
    if any(a > b for a, b in zip(u, v)):
        return zero
    e = sum((v[i]-u[i])*u[j] for i in range(3) for j in range(i+1, 3))
    return Q**e * prod(gaussian(b, a) for a, b in zip(u, v))

for k in range(1, 6):
    top = (k, 6-k, 1)
    types = sorted((u for u in product(*(range(d+1) for d in top))
                    if u[2] == 1 or u[1:] == (0, 0)), key=sum)

    # Independent symbolic computation from the kernel, without flag h-vectors.
    # A=(zeta^rev)^sgn, B=zeta^sgn, K=A^{-1} B.
    # H*=(1-x)(K-xI)^{-1}=F A, where F^{-1}=(B-xA)/(1-x).
    F = {}
    for v in types:
        r = sum(v)
        if r == 0:
            F[v] = [one]
            continue
        fv = [zero]*(r+1)
        for u, fu in F.items():
            n = count(u, v)
            if n.is_zero:
                continue
            d = r-sum(u)
            w = (-1)**(d+1)*n
            for i, a in enumerate(fu):
                z = w*a
                for j in range(i, i+d+1):
                    fv[j] += z
        F[v] = fv

    h = [zero]*8
    for u, fu in F.items():
        d = 7-sum(u)
        w = (-1)**d*count(u, top)
        for i, a in enumerate(fu):
            h[d+i] += w*a

    assert h[7].is_zero and h[:7] == h[:7][::-1]
    g = []
    for j in range(4):
        g.append(h[j] - sum(comb(6-2*i, j-i)*p for i, p in enumerate(g)))
    d, c, b, a = g
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

    print("k", k, "gamma at 2", [p.eval(2) for p in g],
          "gamma leading coefficients", [p.LC() for p in g],
          "gamma minimum shifted coefficients", [min(p.shift(2).all_coeffs()) for p in g])
    print("disc degree, leading coefficient, minimum shifted coefficient",
          D.degree(), D.LC(), min(D.shift(2).all_coeffs()))

    ends, even = [], []
    for (lo, hi), m in D.intervals(eps=sp.Rational(1, 10**6)):
        if m % 2 == 0:
            even.append((lo, hi, m))
        else:
            assert m == 1
            j = int(sp.floor(100*lo))
            assert j < 100*lo <= 100*hi < j+1
            ends.append(j)
    assert D.degree() % 2 == 0 and D.LC() > 0 and len(ends) % 2 == 0
    assert all(lo == hi == 0 for lo, hi, m in even)
    assert not any(l < 0 <= r for l, r in zip(ends[::2], ends[1::2]))
    print("negative intervals, endpoints encoded by hundredth bins:",
          list(zip(ends[::2], ends[1::2])), "even roots:", even, flush=True)
```
