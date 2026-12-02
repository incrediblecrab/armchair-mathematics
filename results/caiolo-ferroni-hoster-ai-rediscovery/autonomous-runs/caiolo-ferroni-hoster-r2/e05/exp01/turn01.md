```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

x, t, v = sp.symbols("x t v")
Z = sp.Poly(0, x, domain=sp.ZZ)
O = sp.Poly(1, x, domain=sp.ZZ)

@cache
def gaussian(s, n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(s, n-1, k-1) + s**k * gaussian(s, n-1, k)

@cache
def weight(gap, final=False):
    assert gap > 0
    return sp.Poly.from_list([(-1)**(gap+1)] * (gap+1-int(final)), x, domain=sp.ZZ)

def graph_sums(s, d):
    D = d-1
    pg = [O]
    for j in range(1, d+1):
        pg.append(sum((gaussian(s, j, i)*weight(j-i)*pg[i] for i in range(j)), Z))

    # For b != 0 the graph restriction has a full PG at infinity (ker b).
    # All extra points are in the affine chart b.v = 1.
    sums = [(gaussian(s, d, j) + (s**d-1)*gaussian(s, D, j))*pg[j]
            for j in range(d+1)]
    infinity = [sum((gaussian(s, h, i)*weight(h+1-i)*pg[i]
                     for i in range(h+1)), Z) for h in range(D+1)]

    profiles = Counter()
    for k in range(D+1):
        tails = comb(D, k)*(s-1)**k  # functionals with k nonzero tail coordinates
        profiles["star", D-k] += tails  # b_1=1: center and D-k punctured axes
        if k:
            profiles["simplex", k] += (s-1)*tails  # b_1!=1: k independent affine points
    assert 1 + sum(profiles.values()) + (s-2) == s**d

    for (kind, n), multiplicity in profiles.items():
        # Inclusion-exclusion weights grouped by dimension of affine span.
        ie = Counter()
        if kind == "simplex":
            for j in range(1, n+1):
                ie[j-1] += (-1)**(j+1)*comb(n, j)
        else:
            ie[0] = 1
            for j in range(1, n+1):
                a = (-1)**(j+1)*comb(n, j)*(s-1)**j
                ie[j-1] += a
                ie[j] -= a
            # Subsets taking two points on one axis cancel upon toggling the center.

        affine = []
        for h in range(D+1):
            meeting = sum(c*gaussian(s, D-a, h-a) for a, c in ie.items() if a <= h)
            assert 0 < meeting <= s**(D-h)*gaussian(s, D, h)
            # Every affine superspace of an already meeting flat also meets the points.
            total = meeting*infinity[h] + sum(
                (gaussian(s, D-i, h-i)*weight(h-i)*affine[i] for i in range(h)), Z)
            affine.append(total)
            sums[h+1] += multiplicity*total

    # Each trace functional on a j-space was seen in s^(d-j) global functionals.
    return [p.exquo_ground(s**(d-j)) for j, p in enumerate(sums)]

def finite_rows(s, d, G):
    # Row i is [u^i] H*, u=q/s. Graphs of projected rank i contribute u^i G[i].
    # A vertical flat is uniquely specified by its projected subspace.
    rows = []
    for i in range(d+1):
        vertical = {}
        for j in range(i, d):
            vertical[j] = gaussian(s, d-i, j-i)*weight(j+1-i)*G[i] + sum(
                (gaussian(s, d-h, j-h)*weight(j-h)*vertical[h] for h in range(i, j)), Z)
        rows.append(weight(d+1-i, True)*G[i] + sum(
            (weight(d-h, True)*p for h, p in vertical.items()), Z))
    assert rows[-1] == G[d]
    return rows

def sturm(p):
    p = p.sqf_part()
    seq = p.sturm()
    def variations(vals):
        signs = [sp.sign(a) for a in vals if a != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (p.degree(), variations([(-1)**f.degree()*f.LC() for f in seq]),
            variations([f.nth(0) for f in seq]), variations([f.LC() for f in seq]))

def gamma(p, d):
    a = []
    for i in range(d//2+1):
        a.append(p.nth(i) - sum(c*comb(d-2*j, i-j) for j, c in enumerate(a)))
    for i in range(d+1):
        assert p.nth(i) == sum(c*comb(d-2*j, i-j) for j, c in enumerate(a) if j <= i)
    return a

def positive_on_ray(p):
    # Certificate on v>=0: coefficient minimum and constant, or exact Sturm count.
    if p.is_zero or p.nth(0) <= 0:
        return ("not certified",)
    m = min(p.all_coeffs())
    if m >= 0:
        return ("coefficients", p.degree(), m, p.nth(0))
    _, _, at_zero, at_inf = sturm(p)
    return ("positive-root count", at_zero-at_inf, p.nth(0))

cases = {}
for d in (5, 6):
    for s in (2, 3):
        G = graph_sums(s, d)
        cases[s, d] = G
        print("LIMIT", (s, d), "hyperplanes", s**d-s+2,
              "gamma ascending", gamma(G[d], d),
              "(sqf degree,V(-inf),V(0),V(+inf))", sturm(G[d]), flush=True)

for (s, d), G in cases.items():
    rows = finite_rows(s, d, G)
    Dsq, left, _, right = sturm(G[d])
    if left-right < Dsq:
        for m in range(1, 101):
            u = s**(m-1)
            p = sum((u**i*f for i, f in enumerate(rows)), Z)
            cert = sturm(p)
            if cert[1]-cert[3] < cert[0]:
                print("FINITE HIT", (s, d, m), "H* ascending", p.all_coeffs()[::-1],
                      "Sturm", cert, flush=True)
                break
        else:
            print("No finite hit through m=100", (s, d))
    else:
        # A passing limit alone does not exclude small m. For d=5,6 the finite
        # gamma polynomial is quadratic or cubic, so its discriminant suffices.
        g = [gamma(f, d) for f in rows]
        c = [sp.Poly(sum(a[j]*(1+v)**i for i, a in enumerate(g)), v)
             for j in range(d//2+1)]
        expr = sum(p.as_expr()*t**j for j, p in enumerate(c))
        disc = sp.Poly(sp.discriminant(expr, t), v)
        print("FINITE FAMILY", (s, d), "v=q/s-1",
              "gamma coefficient positivity", [positive_on_ray(p) for p in c],
              "discriminant positivity", positive_on_ray(disc), flush=True)
```
