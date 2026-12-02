```python
from functools import cache
from itertools import accumulate
from math import comb
from time import monotonic
import sympy as s

# Upgrade the finite higher-rank Sturm tests to certificates for all integer m.
y = s.Symbol("y")
R = 24

@cache
def gamma_rows(m):
    W, T, rows = [1], [[1]], [()]
    for r in range(1, R + 1):
        c = 1 + (r-1)*m
        W = [c*a+b for a,b in zip(W+[0], [0]+W)]
        diff = [0]*(r+1)
        for b in range(r-1):
            for i,v in enumerate(T[b]):
                w = W[b]*v
                diff[i+1] += w
                diff[i+r-b] -= w
        T.append(list(accumulate(diff))[:r])
        h = T[r].copy()
        for b in range(r):
            for i,v in enumerate(T[b]):
                h[i] += W[b]*v
        assert h == h[::-1] and h[0] == W[0]
        g = []
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(g)))
        rows.append(tuple(g))
    return rows

def differences(vals, right=False):
    out = []
    while vals:
        out.append(vals[-1] if right else vals[0])
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return out

start = monotonic()
for r in range(8, R+1):
    d = (r-1)//2
    # Each gamma coefficient has m-degree <= r-1: the degrees telescope
    # along a W-chain, with the final transition to rank 0 saving one.
    # Subresultant of y-degree d-i has determinant size 2*i-1 for i>=1.
    bounds = [(r-1)*max(1,2*i-1) for i in range(d+1)]
    U = 3 + bounds[-1]
    cols = [[] for _ in range(2*d+1)]
    for m in range(2,U+1):
        g = gamma_rows(m)[r]
        P = s.Poly.from_list(g[::-1], y, domain=s.ZZ)
        seq = P.subresultants(P.diff())
        if [p.degree() for p in seq] != list(range(d,-1,-1)):
            Q = P.sqf_part()
            print("Irregular subresultants:", (r,m), "gamma =", g,
                  "square-free degree, negative-root count =",
                  (Q.degree(), Q.count_roots(-s.oo,0)), flush=True)
            raise SystemExit
        for i,p in enumerate(seq):
            # For unit degree drops, R_{i+2} is a POSITIVE multiple of
            # rem(R_i,R_{i+1}) (the pseudo-division scalings are squares).
            # This orientation therefore gives the signed Sturm remainders.
            sign = (-1)**(i*(i-1)//2)
            cols[2*i].append(sign*int(p.LC()))
            if i < d:
                cols[2*i+1].append(sign*int(p.TC()))
    failures = []
    tail_only = 0
    for j,col in enumerate(cols):
        B = bounds[j//2]
        newton = differences(col[:B+2])
        assert newton[-1] == 0
        # f(2+t) = sum_i Delta^i f(2) binom(t,i); t a nonnegative integer.
        if newton[0] > 0 and min(newton) >= 0:
            continue
        # Alternative: at U use backward differences, with coefficients
        # binom(t+i-1,i) for extrapolation to U+t, t>=1.
        back = differences(col[-B-1:], right=True)
        if min(col) > 0 and min(back) >= 0:
            tail_only += 1
        else:
            failures.append(j)
    if failures:
        print("Inconclusive parameter certificate:", r, "columns", failures, flush=True)
    else:
        print("r =", r, "ALL integer m >= 2: sqf degree, V(-inf), V(0) =",
              (d,d,0), "; positive Sturm endpoint polynomials =", len(cols),
              "; max interpolation degree =", bounds[-1],
              "; columns needing tail fallback =", tail_only, flush=True)
    if monotonic()-start > 185:
        break
```
