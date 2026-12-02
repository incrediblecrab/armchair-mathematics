```python
from functools import cache
from math import prod
import sympy as sp

t = sp.Symbol("t")

@cache
def N(s, k, i):
    a = prod(s**k - s**j for j in range(i))
    b = prod(s**i - s**j for j in range(i))
    n, rem = divmod(a, b)
    assert rem == 0
    return n

@cache
def J(s, d, k):
    full = (1 << (d - 1)) - 1
    beta = []
    for mask in range(full + 1):
        dim, count = k, 1
        for i in range(d - 1, 0, -1):
            if mask & (1 << (i - 1)):
                count *= N(s, dim, i)
                dim = i
        beta.append(count)
    for j in range(d - 1):
        bit = 1 << j
        for mask in range(full + 1):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0] * (d // 2 + 1)
    for S in range(full + 1):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[full ^ S]
    return sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)

def finite(s, m, K):
    ordinary = N(s, 2*m, 8) - K*N(s, m, 8)
    assert ordinary >= 0
    return K*J(s, 8, m) + ordinary*J(s, 8, 8) - J(s, 8, 2*m)

def brackets(p, s):
    # Isolate roots in y=t/s, then round the bounds OUTWARD to 1/1000.
    scaled = p.compose(sp.Poly(s*t, t)).primitive()[1]
    result = []
    for (a, b), mult in scaled.intervals(eps=sp.Rational(1, 100000)):
        assert mult == 1 and b < 0, (a, b, mult)
        result.append((int(sp.floor(1000*a)), int(sp.ceiling(1000*b))))
    assert len(result) == p.degree(), ("nonreal roots", result)
    return result

for s in (2, 3, 4, 5, 7, 8, 11, 16, 32, 101):
    A, B = J(s, 7, 7), J(s, 8, 8)
    W = A.diff()*B - A*B.diff()
    print("s =", s, "gcd degree =", A.gcd(B).degree(),
          "Wronskian real-root count =", W.count_roots(-sp.oo, sp.oo))
    if s == 2:
        print("J77, J88 at 2, constant first:",
              A.all_coeffs()[::-1], B.all_coeffs()[::-1])
    ra, rb = brackets(A, s), brackets(B, s)
    print("strict limiting interlacing certified:",
          all(rb[j][1] < ra[j][0] and ra[j][1] < rb[j+1][0]
              for j in range(3)))
    rows = [[(-sp.oo, -sp.oo)] + ra, rb]
    for m in (9, 10, 16, 32):
        for K in (0, s**(8*m)):
            p = finite(s, m, K)
            assert p.degree() == 4
            nneg = p.count_roots(-sp.oo, 0)
            if nneg != 4:
                print("FINITE EXCEPTION", s, m, K, "negative Sturm count", nneg,
                      "gamma, constant first", p.all_coeffs()[::-1], flush=True)
                raise SystemExit
            rows.append(brackets(p, s))
            if (s, m, K) == (2, 9, 2**72):
                print("full design at (2,9), gamma constant first:",
                      p.all_coeffs()[::-1])
    # Any point in each open gap gives common alternating signs; because
    # finite(s,m,K) is affine in K, this covers every intermediate integer K.
    gaps = [(max(row[j][1] for row in rows),
             min(row[j+1][0] for row in rows)) for j in range(3)]
    print("common separator gaps in 1000*t/s:", gaps,
          "all nonempty:", all(a < b for a, b in gaps), flush=True)
```
