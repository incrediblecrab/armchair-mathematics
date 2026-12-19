```python
from math import comb, isqrt
from collections import Counter
import sympy as sp

a, p, q, s = sp.symbols("a p q s")
sizes = sp.diag(a, p, q, s, s, s)
J = sp.ones(3)
blocks = []
for sign in (1, -1):
    T = sp.Matrix([[1, 1, 1], [0, 1 + sign, 1], [0, 1, 1 + sign]])
    M = J.row_join(T).col_join(T.T.row_join(J)) * sizes  # quotient of A+I
    blocks.append(sp.lambdify((a, p, q, s), M.charpoly().all_coeffs(), "math"))

def index_bounds(k, s, p, q, sign, scale):
    D = k + 3*s - 1
    ds = [D - sign*(p+q), D + sign*p, D + sign*q]
    terms = [(k*(k-1), D*D)]
    for i, d in enumerate(ds):
        terms += [(2*s*(d-3*s+1), D*d), (s*(s-1), d*d)]
        terms += [(2*s*s, d*f) for f in ds[:i]]
    lo = hi = 0
    for e, v in terms:
        n = (e*scale)**2
        u = isqrt(n//v)
        lo += u
        hi += u + (u*u*v != n)
    return lo, hi

def above(polys, h, den):
    # Descartes after a rational shift is exact: all roots are real.
    total = 0
    for c in polys:
        powers = [c[i] * den**i for i in range(7)]
        shifted = [sum(comb(6-j, i-j)*powers[j]*h**(i-j)
                       for j in range(i+1)) for i in range(7)]
        signs = [z > 0 for z in shifted if z]
        total += sum(x != y for x, y in zip(signs, signs[1:]))
    return total

def run(k, s, p, q, example=False):
    K = k + 3*s
    den = 10**32
    while True:
        orig, sw = [index_bounds(k, s, p, q, e, den) for e in (1, -1)]
        if orig[1] < sw[0] or sw[1] < orig[0]:
            break
        den *= 10**16
        if den > 10**128:
            raise ArithmeticError(("unresolved orientation", k, s, p, q))
    orient, (lo, hi) = ("original", orig) if orig[1] < sw[0] else ("switched", sw)
    num = K*K-4*s*(p+q)
    screen = "hit" if hi*K < num*den else "miss" if lo*K >= num*den else "unresolved"
    polys = [f(k-p-q, p, q, s) for f in blocks]
    counts = [above([c], lo, den) for c in polys]
    assert counts == [above([c], hi, den) for c in polys]
    if example:
        unit = 10**10
        l, r = k*unit-1, 2*K*unit
        while r-l > 1:
            m = (l+r)//2
            if above(polys, m, unit) >= 2:
                l = m
            else:
                r = m
        g0 = (lo*unit - r*den)//den
        g1 = -((l*den - hi*unit)//den)
        print("example (k,s,p,q)", (k,s,p,q), orient, "counts", counts,
              "R* bounds / 10^32" if den == 10**32 else f"R* bounds / {den}",
              (lo,hi), "gap bounds / 10^10", (g0,g1))
        if (k,s,p,q) == (3,1,1,1):
            print("A+I quotient characteristic coefficients, even then odd:", polys)
    return orient, screen, tuple(counts)

grid = {(k,s,p,q) for k in range(3,40) for s in range(1,(42-k)//3+1)
        for q in range(1,k-1) for p in range(1,min(q,k-1-q)+1)}
extra = {(k,s,p,q) for k in (10,100,1000,10**5,10**8)
         for s in (1,3,k,10*k,10**5)
         for p,q in ((1,1),(1,k-2),((k-1)//2,k//2),(k//5,k//3))}
examples = {(3,1,1,1), (10,1,1,1), (100,1,1,1), (1000,1,1,1),
            (10**8,1,1,1), (100,1,49,50), (10,10**5,1,8)}
print("exact grid: K<=42, p<=q;", len(grid), "tuples")
outcomes = Counter(run(*v, example=v in examples) for v in sorted(grid | extra))
print("distinct tuples", sum(outcomes.values()))
print("(lower orientation, rational screen, even/odd root counts above R*-1):", outcomes)
```
