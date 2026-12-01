```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from collections import Counter
import sympy as sp

y, t = sp.symbols("y t")  # y = m - 2
Y = sp.Poly(y, y, domain=sp.ZZ)
ONE = Y**0
ZERO = ONE - ONE

@cache
def stir(n, q):
    if q < 0 or q > n:
        return 0
    if n == 0:
        return int(q == 0)
    return q * stir(n-1, q) + stir(n-1, q-1)

@cache
def transitions(s, u, q, m):
    # u counts effectively unmarked coordinates; a pre-existing zero
    # block is equivalent, for all subsequent restrictions, to u=0.
    out = []
    for v in range(min(q, u) + 1):
        a = comb(u, v) * sum(
            (-1)**j * comb(u-v, j) * stir(s-v-j, q-v-j)
            for j in range(min(u-v, q-v) + 1)
        ) * m**(s-q)
        if v == 0:
            for z in range(1, s-q+1):
                choices = s-u if z == 1 else comb(s, z)
                a += choices * stir(s-z, q) * m**(s-z-q)
        assert a >= 0
        if a:
            out.append((v, a))
    return tuple(out)

@cache
def flag(s, u, mask, m):
    if not mask:
        return 1
    jump = (mask & -mask).bit_length()
    q = s-jump
    return sum(a * flag(q, v, mask >> jump, m)
               for v, a in transitions(s, u, q, m))

def gamma(r, k, m):
    full = (1 << (r-1)) - 1
    h = [flag(r, r-k, b, m) for b in range(full+1)]
    # Independently check every characteristic coefficient by the
    # alternating-chain formula for the Mobius numbers of the flats.
    w = [0]*r
    for b, f in enumerate(h):
        w[b.bit_length()] += (-1)**b.bit_count() * f
    w.append(-sum(w))
    expected = [1]
    for e in [i*m+1 for i in range(r-1)] + [(r-1)*(m-1)+k]:
        expected = [a-e*b for a, b in zip(expected+[0], [0]+expected)]
    assert w == expected, (r, k, m, w, expected)
    for i in range(r-1):
        bit = 1 << i
        for b in range(full+1):
            if b & bit:
                h[b] -= h[b ^ bit]
    g = [0]*((r-1)//2+1)
    for b in range(1 << (r-2)):
        if not (b & (b << 1)):
            g[b.bit_count()] += h[full ^ b]
    assert g[0] == abs(w[-1])
    return g

def interpolate(vals):
    vals = list(vals)
    p, basis = ZERO, ONE
    for j in range(len(vals)):
        a, rem = divmod(vals[0], factorial(j))
        assert not rem
        p += a * basis
        basis *= Y-j
        vals = [b-a for a, b in zip(vals, vals[1:])]
    return p

def disc(g):
    if len(g) == 4:
        d, c, b, a = g
        return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    e, d, c, b, a = g
    I = c*c-3*b*d+12*a*e
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return (4*I**3-J**2).exquo_ground(27)

def positive(p):
    return p.TC() > 0 and min(p.all_coeffs()) >= 0

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), gens=t, domain=sp.QQ)
    seq = p.sqf_part().sturm()
    return (p.sqf_part().degree(),
            variations([sp.sign(h.LC())*(-1)**(h.degree()%2) for h in seq]),
            variations([sp.sign(h.TC()) for h in seq]),
            variations([sp.sign(h.LC()) for h in seq]))

def cutpoly(g, u):
    p, q, d = u.numerator, u.denominator, len(g)-1
    return sum((c*(-p)**i*q**(d-i) for i, c in enumerate(g)), ZERO)

grid = sorted({Fraction(j) * Fraction(2)**e
               for j in range(1, 16, 2) for e in range(-10, 5)})
for r in range(7, 11):
    d = (r-1)//2
    gs = []
    for k in range(r+1):
        samples = [gamma(r, k, m) for m in range(2, r+3)]
        g = [interpolate(col) for col in zip(*samples)]
        assert [p.eval(15) for p in g] == gamma(r, k, 17)
        gs.append(g)
    affine = all(gs[k][i] == gs[0][i]+k*(gs[1][i]-gs[0][i])
                 for i in range(d+1) for k in range(r+1))
    print("rank", r, "affine in k:", affine,
          "sample G ascending (k=1,m=2):", [p.TC() for p in gs[1]],
          "coefficients of m^(r-1):", [p.nth(r-1) for p in gs[1]], flush=True)

    profiles, discdegrees, sfdegrees = Counter(), set(), set()
    problems = []
    for k, g in enumerate(gs[1:-1], 1):
        delta = disc(g)
        p2 = sp.Poly.from_list([p.TC() for p in reversed(g)], gens=t)
        assert delta.TC() == p2.discriminant()
        profiles[sturm([p.TC() for p in g])] += 1
        discdegrees.add(delta.degree())
        if delta.is_zero:
            problems.append((k, "identically zero discriminant"))
            continue
        sf = delta.sqf_part()
        sfdegrees.add(sf.degree())
        for label, h in [("leading", g[-1]), ("constant", g[0]),
                         ("sqfree discriminant", sf)]:
            if h.LC() < 0:
                h = -h
            if not positive(h):
                intervals = h.intervals(inf=0, eps=sp.Rational(1, 8))
                if intervals:
                    problems.append((k, label, intervals))
    print("interior Sturm (sqfree degree,V(-inf),V(0),V(+inf)) at m=2:",
          dict(profiles), "disc degrees", sorted(discdegrees),
          "sqfree degrees", sorted(sfdegrees), "exceptions in y>=0:", problems,
          flush=True)

    family = (gs[0], gs[-1]) if affine else gs
    # Select simple common rational cuts with signs certified
    # coefficientwise in y at both k endpoints (or at every k).
    paths = {0: (0, ())}
    for u in grid:
        vals = [cutpoly(g, u) for g in family]
        for j in range(d-1, 0, -1):
            if j-1 in paths and all(positive((-1)**j*v) for v in vals):
                cost, prev = paths[j-1]
                candidate = (cost+u.numerator+u.denominator, prev+(u,))
                if j not in paths or candidate < paths[j]:
                    paths[j] = candidate
    if d-1 in paths:
        cuts = paths[d-1][1]
        minima = []
        for g in gs[1:-1]:
            certs = [g[0]] + [(-1)**j*cutpoly(g, u)
                              for j, u in enumerate(cuts, 1)] + [g[-1]]
            minima.append([min(p.all_coeffs()) for p in certs])
        print("common cuts t:", tuple(str(-u) for u in cuts),
              "min coefficient across interior k, in certificate order:",
              [min(col) for col in zip(*minima)], flush=True)
    else:
        print("no complete common cut sequence on grid", flush=True)
```
