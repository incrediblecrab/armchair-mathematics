```python
from collections import defaultdict, Counter
from functools import cache
from fractions import Fraction
from math import comb, factorial
import sympy as sp

u, t = sp.symbols("u t")  # u = m - 2

@cache
def stir(n, c):
    if n < 0 or c < 0 or c > n:
        return 0
    if n == 0:
        return int(c == 0)
    return c * stir(n-1, c) + stir(n-1, c-1)

@cache
def step(b, a, z, c, m):
    # a counts unmarked singleton blocks; it is irrelevant after zero exists.
    out = defaultdict(int)
    for s in range(b-c+1):
        ways = comb(b, s) - (a if not z and s == 1 else 0)
        if z or s:
            out[(0, True)] += ways * stir(b-s, c) * m**(b-s-c)
        else:
            for j in range(min(c, a)+1):
                # Exactly j of the a distinguished blocks remain singletons.
                n = comb(a, j) * sum((-1)**i * comb(a-j, i) * stir(b-j-i, c-j-i)
                                     for i in range(a-j+1))
                assert n >= 0
                out[(j, False)] += n * m**(b-c)
    return tuple((j, zz, n) for (j, zz), n in out.items() if n)

@cache
def flag(b, a, z, mask, m):
    if not mask:
        return 1
    c = mask.bit_length()  # bit c-1 requests a flat with c nonzero blocks
    rest = mask ^ (1 << (c-1))
    return sum(n * flag(c, j, zz, rest, m) for j, zz, n in step(b, a, z, c, m))

def gamma(r, k, m):
    full = (1 << (r-1)) - 1
    f = [flag(r, r-k, False, mask, m) for mask in range(full+1)]
    # Independently check all Whitney numbers of the first kind.
    w = [1] + [0]*r
    for mask in range(1, full+1):
        h = r - (mask & -mask).bit_length()
        w[h] += (-1)**mask.bit_count() * f[mask]
    w[r] = -sum(w)
    expected = [1]
    for e in [1+j*m for j in range(r-1)] + [(r-1)*(m-1)+k]:
        expected = [x-y*e for x, y in zip(expected+[0], [0]+expected)]
    assert w == expected, (r, k, m, w, expected)
    for i in range(r-1):
        bit = 1 << i
        for mask in range(full+1):
            if mask & bit:
                f[mask] -= f[mask ^ bit]
    g = [0]*((r-1)//2+1)
    for S in range(0, full+1, 2):  # rank r-1 (bit 0) is excluded
        if not (S & (S >> 1)):
            g[S.bit_count()] += f[full ^ S]
    return tuple(g)

def interp(vals):
    # Integer monomial coefficients, in ascending powers of u.
    out = [0]*len(vals)
    basis = [1]
    for j in range(len(out)):
        a, rem = divmod(vals[0], factorial(j))
        assert not rem
        for i, v in enumerate(basis):
            out[i] += a*v
        vals = [y-x for x, y in zip(vals, vals[1:])]
        basis = [x-j*y for x, y in zip([0]+basis, basis+[0])]
    return out

def value(p, z):
    v = 0
    for a in reversed(p):
        v = v*z+a
    return v

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    f = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    sf = f.sqf_part()
    seq = sf.sturm()
    v0 = variations(sp.sign(p.eval(0)) for p in seq)
    vm = variations(sp.sign(p.LC())*(-1)**p.degree() for p in seq)
    return f.degree(), sf.degree(), vm, v0

def halfline_events(p):
    # A same-sign shifted coefficient list is already a no-event certificate.
    co = p.all_coeffs()
    if p.eval(0) and (all(a >= 0 for a in co) or all(a <= 0 for a in co)):
        return []
    return [I for I, mult in p.intervals(inf=0, eps=sp.Rational(1, 4))]

def common_cuts(arrays, d):
    grid = sorted({Fraction(n, q) for n in range(1, 17) for q in range(1, 129)})
    groups = [[1, []]]
    for q in grid:
        n, den = q.numerator, q.denominator
        weights = [(-n)**i * den**(d-i) for i in range(d+1)]
        vals = [sum(w*a for w, a in zip(weights, col))
                for A in arrays for col in zip(*A)]
        sign = 1 if min(vals) > 0 else -1 if max(vals) < 0 else 0
        if sign:
            if groups[-1][0] != sign:
                groups.append([sign, []])
            groups[-1][1].append(q)
    if groups[-1][0] != (-1)**d:
        groups.append([(-1)**d, []])
    if len(groups) != d+1:
        return None
    return [str(-min(qs, key=lambda q:(q.numerator+q.denominator, q)))
            for _, qs in groups[1:-1]]

for r in range(7, 11):
    d = (r-1)//2
    arrays, stats = [], Counter()
    critical = []
    pos_disc = 0
    for k in range(r+1):
        samples = [gamma(r, k, m) for m in range(2, r+3)]
        A = [interp(list(col[:-1])) for col in zip(*samples)]
        assert [value(p, r) for p in A] == list(samples[-1])
        arrays.append(A)
        polys = [sp.Poly.from_list(p[::-1], u, domain=sp.ZZ) for p in A]
        P = sp.Poly.from_list([p.as_expr() for p in polys[::-1]], t, domain=sp.ZZ[u])
        D = sp.Poly(P.discriminant(), u, domain=sp.ZZ)
        assert not D.is_zero and P.degree() == d
        pos_disc += int(all(x > 0 for x in D.all_coeffs()))
        events = [I for p in (polys[0], polys[-1], D) for I in halfline_events(p)]
        if events:
            critical.append((k, events))
        tests = {0}
        for I in events:
            for endpoint in I:
                tests.update(v for j in (-1, 0, 1, 2) if (v := int(sp.floor(endpoint))+j) >= 0)
        for h in sorted(tests):
            g = [value(p, h) for p in A]
            assert min(g) > 0
            deg, sd, vm, v0 = sturm(g)
            stats[(deg, sd, vm, v0)] += 1
            if vm-v0 < sd:
                H = sp.Poly(sum(c*t**j*(1+t)**(r-1-2*j) for j, c in enumerate(g)), t)
                print("COUNTEREXAMPLE (r,k,m)", (r, k, h+2), "G", g, "H*", H.as_expr(),
                      "Sturm (deg,sqfdeg,V(-inf),V(0))", (deg, sd, vm, v0), flush=True)
                raise SystemExit
        if k == r//2:
            print("sample (r,k,m)", (r,k,2), "G ascending", samples[0], flush=True)
    affine = all(r*(a-b) == k*(c-b)
                 for k, A in enumerate(arrays)
                 for p, q, s in zip(A, arrays[0], arrays[-1])
                 for a, b, c in zip(p, q, s))
    cuts = common_cuts([arrays[0], arrays[-1]] if affine else arrays, d)
    print("r", r, "pairs", r+1, "critical intervals (u>=0)", critical,
          "strictly positive shifted discriminant coefficients in", pos_disc,
          "Sturm tuples/counts", dict(stats), "affine in k", affine,
          "common cuts in t", cuts, flush=True)
```
