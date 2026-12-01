```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import accumulate
from math import comb
import sympy as sp

R = 18
grid = (2, 3, 4, 8, 32)
t = sp.Symbol("t")

@cache
def S(n, b):
    if b == 0:
        return int(n == 0)
    if b > n:
        return 0
    return S(n - 1, b - 1) + b * S(n - 1, b)

@cache
def flat_terms(n, k):
    terms = []
    u = n - k
    for b in range(n):
        for s in range(min(u, b) + 1):
            # Choose the unmarked singletons; forbid any more by inclusion-exclusion.
            c = comb(u, s) * sum((-1)**i * comb(u-s, i) * S(n-s-i, b-s-i)
                                 for i in range(min(u-s, b-s) + 1))
            assert c >= 0
            if c:
                terms.append((b, b-s, n-b, c))
        for z in range(1, n-b+1):
            c = (k if z == 1 else comb(n, z)) * S(n-z, b)
            if c:
                terms.append((b, b, n-z-b, c))
    return terms

def characteristic(n, k, m):
    p = [1]
    for a in [1+i*m for i in range(n-1)] + [(n-1)*(m-1)+k]:
        p = [v-a*w for v, w in zip([0]+p, p+[0])]
    return p

def compute(m):
    H, chi, G = {(0, 0): (1,)}, {(0, 0): [1]}, {}
    @cache
    def convolve(b, j, gap):
        h = H[b, j]
        a = [0] * (len(h)+gap+1)
        for i, v in enumerate(h):
            a[i] += v
            a[i+gap+1] -= v
        return tuple(accumulate(a[:-1]))

    for n in range(1, R+1):
        for k in range(int(n == 1), n+1):  # (1,0) is nonessential and never needed.
            N = defaultdict(int)
            for b, j, e, c in flat_terms(n, k):
                N[b, j] += c*m**e
            chi[n, k] = characteristic(n, k, m)
            audit = chi[n, k].copy()  # ambient flat
            h = [0]*n + [(-1)**n]
            for (b, j), c in N.items():
                for i, v in enumerate(chi[b, j]):
                    audit[i] += c*v
                gap = n-b
                weight = -(-1)**gap*c
                for i, v in enumerate(convolve(b, j, gap)):
                    h[i] += weight*v
            assert audit == [0]*n+[1], (n, k, m, "characteristic identity")
            assert h.pop() == 0
            assert h == h[::-1] and h[0] == (-1)**n*chi[n, k][0] > 0
            H[n, k] = tuple(h)
            g = []
            for i in range((n-1)//2+1):
                g.append(h[i])
                for a in range(n-2*i):
                    h[i+a] -= g[-1]*comb(n-1-2*i, a)
            assert not any(h) and min(g) > 0
            G[n, k] = tuple(g)
    return H, G

# Extra exact evaluations interpolate dependence on m; no extra matroid family.
data = {m: compute(m) for m in sorted(set(range(2, R+2)) | set(grid))}
print("Sample (n,k,m)=(7,3,4), ascending H*, G:",
      data[4][0][7,3], data[4][1][7,3])
affine = all(n*v == (n-k)*a+k*b
             for H, G in data.values() for (n,k), g in G.items() if n >= 2
             for v,a,b in zip(g,G[n,0],G[n,n]))
print("All computed gamma vectors affine in k at fixed n,m:", affine)

def polynomial(coeffs):
    return sp.Poly.from_list(list(reversed(coeffs)), gens=t, domain=sp.ZZ)

def isolate_magnitudes(g):
    p = polynomial([v*(-1)**i for i,v in enumerate(g)])
    intervals = p.intervals(eps=sp.Rational(1, 2**44))
    if len(intervals) != p.degree() or any(a <= 0 or e != 1 for (a,b),e in intervals):
        return None
    return [(Fraction(a), Fraction(b)) for (a,b),e in intervals]

def choose_cut(L, U):
    powers = [Fraction(2)**i for i in range(-100, 101) if L < Fraction(2)**i < U]
    if powers:
        return powers[len(powers)//2]
    q = 1
    while True:
        a = (L*q).__floor__()+1
        if Fraction(a,q) < U:
            return Fraction(a,q)
        q *= 2

def signed_values(g, cuts):
    d = len(g)-1
    vals = [g[0]]
    for i,c in enumerate(cuts,1):
        p,q = c.numerator,c.denominator
        vals.append((-1)**i * sum(v*(-p)**j*q**(d-j) for j,v in enumerate(g)))
    return vals + [g[-1]]

def newton(vs):
    out = []
    while vs:
        out.append(vs[0])
        vs = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(vs,vs[1:])]
    return out

total = 0
for n in range(7,R+1):
    d = (n-1)//2
    roots = {}
    for m in grid:
        H,G = data[m]
        for k in range(n+1):
            g = G[n,k]
            I = isolate_magnitudes(g)
            if I is None:
                p = polynomial(H[n,k]).sqf_part()
                print("Exceptional case (n,k,m):", (n,k,m), "H* ascending:", H[n,k],
                      "square-free H* degree:", p.degree(), "Sturm negative, positive:",
                      p.count_roots(-sp.oo,0), p.count_roots(0,sp.oo))
                raise SystemExit
            roots[m,k] = I
    total += len(roots)
    cuts = []
    for i in range(d-1):
        L = max(I[i][1] for I in roots.values())
        U = min(I[i+1][0] for I in roots.values())
        if L >= U:
            print("Common gap not certified:", n, i+1, L, U)
            break
        cuts.append(choose_cut(L,U))
    if len(cuts) != d-1:
        continue
    assert all(min(signed_values(data[m][1][n,k],cuts)) > 0 for m,k in roots)

    # deg_m H[n,k] <= n-1: for b>0, flat terms have degree <= n-b
    # and H[b,j] has degree <= b-1; the b=0 term is constant in m.
    bad = []
    minimum = None
    for k in range(n+1):
        D = newton([data[m][1][n,k] for m in range(2,n+2)])
        assert tuple(sum(comb(30,i)*v[j] for i,v in enumerate(D)) for j in range(d+1)) == data[32][1][n,k]
        for order,v in enumerate(D):
            vals = signed_values(v,cuts)
            s = min(vals)
            minimum = s if minimum is None else min(s,minimum)
            if s < 0 or (order == 0 and s == 0):
                bad.append((k,order,vals.index(s),s))
    print("n", n, "cases", len(roots), "degree", d,
          "common cuts from zero outward:", ",".join(str(-c) for c in cuts),
          "min signed Newton coefficient:", minimum, "failures:", len(bad),
          "first:" + str(bad[0]) if bad else "", flush=True)
print("Exactly isolated all gamma roots for", total, "requested parameter triples.")
```
