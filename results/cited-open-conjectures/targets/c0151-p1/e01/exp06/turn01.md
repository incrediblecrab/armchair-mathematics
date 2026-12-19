```python
import sympy as sp
from functools import lru_cache

x, T = sp.symbols("x T")
H = sp.Matrix(7, 7, lambda i, j: int((i-j) % 7 in (2, 3, 4, 5)))
I, C = list(range(7)), [0, 2, 4]

def quotient(supports, counts):
    return sp.Matrix.vstack(*[
        sp.Matrix.hstack(*[
            (counts[b] - int(a == b)) * H.extract(S, U)
            for b, U in enumerate(supports)
        ]) for a, S in enumerate(supports)
    ])

Q = quotient([I, C], [4, T-4])
p = Q.charpoly(x).as_expr()
print("T>4 quotient factors:", sp.factor(p))
print("Full-support contrast:", sp.factor((-H).charpoly(x).as_expr()))
print("Three-cell contrast:", sp.factor((-H.extract(C,C)).charpoly(x).as_expr()))

@lru_cache(None)
def positive_squares(poly, eps):
    lo = hi = 0
    for ((a,b), mult) in sp.polys.polytools.intervals(poly, eps=eps):
        lo += mult * max(a, 0)**2
        hi += mult * max(b, 0)**2
    return lo, hi

def check(t):
    sizes = [t if i in C else 4 for i in I]
    n = sum(sizes)
    supports, counts = ([I], [4]) if t == 4 else ([I,C], [4,t-4])
    q = quotient(supports,counts)
    parts = [(q,1)] + [(-H.extract(S,S),d-1) for S,d in zip(supports,counts)]
    assert sum(M.rows*k for M,k in parts) == n
    assert sum(k*(M*M).trace() for M,k in parts) == sum(
        H[i,j]*(sizes[i]*sizes[j]-min(sizes[i],sizes[j])) for i in I for j in I)
    eps = sp.Rational(1,10**5*n)
    bounds = []
    for M,k in parts:
        a,b = positive_squares(M.charpoly(x).as_poly(x), eps)
        bounds.append((k*a,k*b))
    a,b = map(sum,zip(*bounds))
    gap = (9*a-4*n*n, 9*b-4*n*n)
    return bounds, gap, (9*a/(4*n*n), 9*b/(4*n*n))

tests = sorted(set(range(4,101)) | {10**k for k in range(3,10)})
positive, negative, unresolved = [], [], []
for t in tests:
    parts,(lo,hi),(rlo,rhi) = check(t)
    (positive if lo>0 else negative if hi<0 else unresolved).append(t)
    if t in (4,5,8,16,32,64,100,1000,10**6,10**9) or hi>=0:
        print("T =", t, "s+ component enclosures",
              [(int(sp.floor(a)),int(sp.ceiling(b))) for a,b in parts],
              "9s+ - 4n² enclosure", (int(sp.floor(lo)),int(sp.ceiling(hi))),
              "ratio x 10^9 enclosure", (int(sp.floor(10**9*rlo)),int(sp.ceiling(10**9*rhi))))
print("Certified negative:",len(negative), "positive:",positive,"unresolved:",unresolved)
```
