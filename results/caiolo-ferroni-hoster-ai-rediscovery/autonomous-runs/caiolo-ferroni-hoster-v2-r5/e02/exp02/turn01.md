```python
from math import comb
from functools import cache
import sympy as s

t, m = s.symbols("t m")
R, P = (7, 9, 11, 13), (17, 23, 31)

@cache
def euler(n):
    if n == 0:
        return (1,)
    a = euler(n - 1)
    return tuple((k + 1) * (a[k] if k < len(a) else 0)
                 + (n - k) * (a[k - 1] if k else 0) for k in range(n))

def uniform(r, n, augmented=False):
    d = r - 1 + int(augmented)
    h = [comb(n - 1, r - 1)] + [0] * d
    for j in range(d):
        w = comb(n, j) * comb(n - j - 1, r - j - 1)
        for k, a in enumerate(euler(j)):
            for i in range(1, d - j + 1):
                h[k + i] += w * a
    return h

def gamma(h):
    d = len(h) - 1
    rem, g = list(h), []
    for j in range(d // 2 + 1):
        a = rem[j]
        g.append(a)
        for k in range(d - 2*j + 1):
            rem[j + k] -= a * comb(d - 2*j, k)
    assert not any(rem)
    return g

@cache
def chains(mask, n):
    if not mask:
        return 1
    k = mask.bit_length()
    return comb(n, k) * chains(mask ^ (1 << (k - 1)), k)

def flag_gamma(r, p, omissions):
    coatom = 1 << (r - 2)
    full = 2 * coatom - 1
    beta = [chains(S, p) for S in range(full + 1)]
    for T in range(coatom):
        beta[T | coatom] += omissions * (chains(T, r) - r * chains(T, r - 1))
    for j in range(r - 1):
        bit = 1 << j
        for S in range(full + 1):
            if S & bit:
                beta[S] -= beta[S ^ bit]
    g = [0] * ((r - 1)//2 + 1)
    for S in range(coatom):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[full ^ S]
    return g

def poly(a):
    return s.Poly.from_list(list(reversed(a)), t, domain=s.ZZ)

def variations(signs):
    v = [a for a in signs if a]
    return sum(a != b for a, b in zip(v, v[1:]))

def sturm(g):
    q = g.sqf_part().to_field()
    seq = q.sturm()
    return (variations([s.sign(h.LC()) * (-1)**h.degree() for h in seq]),
            variations([s.sign(h.eval(0)) for h in seq]), q.degree())

def discriminant_pencil(A, B):
    d = len(A) - 1
    # Degree <= 2d-2 in m. Use fixed-degree samples, skipping any LC zero.
    pts = []
    z = 0
    while len(pts) < 2*d - 1:
        if A[-1] + z*B[-1]:
            pts.append((z, poly([a + z*b for a,b in zip(A,B)]).discriminant()))
        z += 1
    return s.Poly(s.interpolate(pts, m), m, domain=s.ZZ)

def separators(polys):
    iso = [g.intervals(eps=s.Rational(1, 10**8)) for g in polys]
    d = polys[0].degree()
    if any(len(row) != d or any(k != 1 or b >= 0 for (a,b),k in row)
           for row in iso):
        return None
    cuts = []
    for j in range(d - 1):
        lo = max(row[j][0][1] for row in iso)
        hi = min(row[j+1][0][0] for row in iso)
        if lo >= hi:
            return None
        for den in range(1, 1001):
            num = s.ceiling(hi * den) - 1
            if num > lo * den:
                cuts.append(s.Rational(num, den))
                break
        else:
            cuts.append((lo + hi)/2)
    for g in polys:
        signs = [s.sign(g.LC()) * (-1)**d] + [s.sign(g.eval(c)) for c in cuts + [0]]
        assert signs == [(-1)**(d-i) for i in range(d+1)]
    return cuts

total = 0
for r in R:
    fnew, fold = uniform(r-1, r, True), uniform(r-1, r-1, True)
    B = gamma([a - r*b for a,b in zip(fnew, fold)])
    print("rank", r, "per-omission gamma correction", B)
    endpoints = []
    for p in P:
        M, remainder = divmod(comb(p, r), p)
        assert remainder == 0
        total += M + 1
        A = gamma(uniform(r, p))
        def coeff(z):
            return [a + z*b for a,b in zip(A,B)]
        assert A == flag_gamma(r, p, 0)
        assert coeff(M) == flag_gamma(r, p, M)
        ends = [poly(A), poly(coeff(M))]
        endpoints.extend(ends)
        D = discriminant_pencil(A, B)
        assert D.eval(M) == ends[1].discriminant()
        L = s.Poly(A[-1] + m*B[-1], m)
        eps = s.Rational(1, 8)
        breaks = [h.intervals(inf=0, sup=M, eps=eps) for h in (D, L)]
        z = M//2
        print(" p,M", (p,M), "admissible discriminant,LC isolators", breaks,
              "Sturm(m,Vminus,Vzero,sqfdeg)", (z, *sturm(poly(coeff(z)))))
        if (r,p) in ((7,17),(13,31)):
            print(" endpoint gamma at M, ascending:", coeff(M))
    cuts = separators(endpoints)
    print(" common negative separators across all three p:", cuts)
    if cuts is None:
        for i,p in enumerate(P):
            print("  pair separators", p, separators(endpoints[2*i:2*i+2]))
print("total integer parameter triples:", total)
```
