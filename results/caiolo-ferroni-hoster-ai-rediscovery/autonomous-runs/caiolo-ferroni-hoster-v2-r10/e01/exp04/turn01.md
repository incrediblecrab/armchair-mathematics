```python
from functools import cache
from math import prod
from fractions import Fraction
import sympy as sp

@cache
def weights(r):
    m = (1 << (r-1)) - 1
    w = [[0] * (m+1) for _ in range((r-1)//2+1)]
    for s in range(1 << (r-2)):
        if s & (s << 1):
            continue
        t = m ^ s
        h = t
        while True:
            w[s.bit_count()][h] += (-1)**(t.bit_count()-h.bit_count())
            if not h:
                break
            h = (h-1) & t
    return w

# Linear map from (1,N_1,...,N_{r-1}) to the gamma vector, Theorem 4.9.
def flag_map(n, r, G):
    w = weights(r)
    cols = [[0]*r for _ in w]
    tails = [1] * (1 << (r-1))
    for mask in range(len(tails)):
        i = (mask & -mask).bit_length()
        rest = mask & (mask-1)
        if rest:
            j = (rest & -rest).bit_length()
            tails[mask] = G(n-i, j-i) * tails[rest]
        for k, row in enumerate(w):
            if row[mask]:
                cols[k][i] += row[mask] * tails[mask]
    return cols

def gamma(cols, N):
    return tuple(sum(a*b for a,b in zip(row,N)) for row in cols)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b - 4*a*c
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

Q = sp.Symbol('q')
qpoly = sp.Poly(Q,Q)
@cache
def GP(n,k):
    if not 0 <= k <= n:
        return sp.Poly(0,Q)
    if k == 0 or k == n:
        return sp.Poly(1,Q)
    return GP(n-1,k) + qpoly**(n-k)*GP(n-1,k-1)

for r,u,v in [(6,3,3),(7,3,4)]:
    n = u+v
    N = [1]+[GP(n,k)-GP(u,k)-GP(v,k) for k in range(1,r)]
    g = gamma(flag_map(n,r,GP), N)
    D = disc(g)
    shifted = D.shift(3)
    print("complementary", (r,u,v), "gamma(q=3)", tuple(p.eval(3) for p in g),
          "disc(q=3)", D.eval(3), "degree", D.degree(),
          "min coeff of D(3+z)", min(shifted.all_coeffs()))
    if r == 6:
        print("D(q) factored:", sp.factor(D.as_expr()))
    if min(shifted.all_coeffs()) <= 0:
        print("root isolation for q>=3:", D.intervals(inf=3))

@cache
def GN(q,n,k):
    if not 0 <= k <= n:
        return 0
    return prod(q**n-q**i for i in range(k)) // prod(q**k-q**i for i in range(k))

stats = {}
for q in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32):
    G = lambda n,k: GN(q,n,k)
    for r in (6,7):
        for n in range(r,31):
            cols = flag_map(n,r,G)
            full = [G(n,k) for k in range(1,r)]
            for family, dims in [('one', [(n-c,) for c in range(1,n)]),
                                 ('two', [(u,n-u) for u in range(1,n//2+1)] if q>=3 else [])]:
                for ds in dims:
                    N = [1]+[full[k-1]-sum(G(d,k) for d in ds) for k in range(1,r)]
                    g = gamma(cols,N)
                    D = disc(g)
                    if min(g) <= 0 or D <= 0:
                        print("exception:", q,n,r,ds,g,D)
                        raise SystemExit
                    scale = g[1]**2 if r==6 else (g[1]*g[2])**2
                    count, best, arg = stats.get((family,r), (0,None,None))
                    if best is None or D*best.denominator < best.numerator*scale:
                        best, arg = Fraction(D,scale), (q,n,ds)
                    stats[family,r] = count+1,best,arg
for key,(count,best,arg) in sorted(stats.items()):
    print(key,"strictly positive:",count,"minimum normalized discriminant at",arg,
          "in [m/1000000,(m+1)/1000000), m =", (10**6*best.numerator)//best.denominator)
```
