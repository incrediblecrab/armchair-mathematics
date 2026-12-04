```python
from functools import lru_cache
from sympy import Poly, QQ, Rational, symbols, ceiling, floor

x = symbols("x")
X = Poly(x, x, domain=QQ)
I = X**0
V = X**2 - I
p = [I, X]
for j in range(2, 41):
    p.append(X*p[-1] - p[-2])

@lru_cache(None)
def gap(m, a, b):
    # Cancel the hub-response denominators symbolically. The omitted
    # factor (D/d)^2 has roots only at 0 and +/-1, retained below.
    d = (X if a else I) * (V if b else I)
    u = 0*d
    if a:
        u += a*d.exquo(X)
    if b:
        u += b*X*d.exquo(V)
    f = d*d*p[m] - 2*d*u*p[m-1] + u*u*p[m-2]
    extra0 = 2*max(a-1, 0)
    extra1 = 2*max(b-1, 0)
    assert f.degree() + extra0 + 2*extra1 == m+2*a+4*b
    roots = []
    for (lo, hi), mult in f.intervals(eps=Rational(1, 10**17), inf=1):
        roots.extend([(lo, hi)]*min(mult, 2))
    if extra1:
        roots += [(1, 1)]*min(extra1, 2)
    roots.sort(reverse=True)
    assert len(roots) >= 2 and roots[1][0] > 1
    (rlo, rhi), (slo, shi) = roots[:2]
    return rlo-shi, rhi-slo

total = 0
best = None
previous_k = None
for n in range(21, 41):
    comets = [(gap(n-2*k, k, 0), k) for k in range((n-2)//2+1)]
    (cl, cu), k = min(comets, key=lambda row: row[0][1])
    assert cl > 0 and all(cl == lo or cu < lo for (lo, hi), j in comets)
    rows = []
    for b in range(2, (n-2)//4+1):
        for a in range((n-4*b-2)//2+1):
            m = n-2*a-4*b
            lo, hi = gap(m, a, b)
            rows.append((lo/cu, hi/cl, (m, a, b)))
    total += len(rows)
    low = min(row[0] for row in rows)
    _, high, obj = min(rows, key=lambda row: row[1])
    if previous_k != k or n in (21, 30, 40) or low <= 1:
        print("n,k,nearest(m,a,b), ratio enclosure /10000:",
              n, k, obj, floor(10000*low), ceiling(10000*high), flush=True)
    previous_k = k
    if best is None or high < best[0]:
        best = (high, n, k, obj, gap(*obj), (cl, cu))
    if low <= 1:
        print("UNRESOLVED OR COUNTEREXAMPLE:", [r for r in rows if r[0] <= 1], flush=True)
print("tuples:", total, "closest (n,k,tuple,family gap interval,comet gap interval):", best[1:])
```
