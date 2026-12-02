```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd

import numpy as np
from sympy import Poly, Symbol, ZZ

t = Symbol("t")

def intersection_types(q, k):
    Q = q**k
    # Lower coefficients of a monic irreducible polynomial, constant first.
    mod = {(2, 2): (1, 1), (2, 3): (1, 1, 0),
           (3, 2): (1, 0), (3, 3): (1, 2, 0)}[q, k]
    digits = [tuple(v // q**i % q for i in range(k)) for v in range(Q)]

    def encode(v):
        return sum((c % q) * q**i for i, c in enumerate(v))

    def mul(a, b):
        v = [0] * (2*k - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                v[i+j] += x*y
        for i in range(2*k-2, k-1, -1):
            for j, c in enumerate(mod):
                v[i-k+j] -= v[i]*c
        return encode(v[:k])

    add = [[encode([x+y for x, y in zip(a, b)]) for b in digits] for a in digits]
    mult = [[mul(a, b) for b in digits] for a in digits]
    pts = [(1, x, y) for x, y in product(range(Q), repeat=2)]
    pts += [(0, 1, y) for y in range(Q)] + [(0, 0, 1)]
    rat = [v for v in pts if max(v) < q]

    def incident(p, normal):
        x, y, z = p
        a, b, c = normal
        return add[add[mult[x][a]][mult[y][b]]][mult[z][c]] == 0

    # Enumerate actual J first. Merge only when rational dimension and
    # strict superspace counts of every already-classified type agree.
    bot, top = (0, 0), (3, 3)
    above = {top: Counter()}
    planes = []
    for normal in pts:
        nr = sum(incident(p, normal) for p in rat)
        alpha = {0: 0, 1: 1, q+1: 2}[nr]
        key = (2, alpha)
        planes.append(key)
        above[key] = Counter({top: 1})

    points = []
    for p in pts:
        c = Counter(T for normal, T in zip(pts, planes) if incident(p, normal))
        assert sum(c.values()) == Q+1
        key = (1, int(max(p) < q), tuple(sorted(c.items())))
        points.append(key)
        c[top] = 1
        above[key] = c
    above[bot] = Counter(planes) + Counter(points) + Counter({top: 1})
    return bot, above

@cache
def gaussian(f, n, i):
    if i == 0 or i == n:
        return 1
    return gaussian(f, n-1, i-1) + f**i * gaussian(f, n-1, i)

@cache
def extensions(f, m, i, c):
    return gaussian(f, m, i) * f**(c*i)

def solver(q, k):
    Q = q**k
    bot, above = intersection_types(q, k)

    @cache
    def times_ones(p, u):
        return tuple(sum(p[max(0, v-u):v+1]) for v in range(len(p)+u))

    @cache
    def H(m, n, J):
        # m,n are remaining dimensions outside the common 3-space.
        j, alpha = J[:2]
        R = m+n+3-j
        if R == 0:
            return (1,)
        out = [0]*R + [(-1)**R]  # V_{S,top}
        for T, multiplicity in ((J, 1), *above[J].items()):
            jp, ap = T[:2]
            for i in range(m+1):
                left = multiplicity * extensions(q, m, i, 3-ap)
                for h in range(n+1):
                    u = i+h+jp-j
                    if not u:
                        continue
                    w = left * extensions(Q, n, h, 3-jp)
                    if u % 2 == 0:
                        w = -w
                    for v, c in enumerate(times_ones(H(m-i, n-h, T), u)):
                        out[v] += w*c
        assert out.pop() == 0 and out == out[::-1]
        # Independent characteristic-polynomial check: an avoiding functional
        # is injective on the right space, then avoids a growing q-span on the left.
        assert out[0] == Q**comb(n+3-j, 2) * q**((3-alpha)*m + comb(m, 2))
        return tuple(out)

    def gamma(a, b):
        p = list(H(a-3, b-3, bot))
        D = a+b-4
        g = []
        for i in range(D//2+1):
            c = p[i]
            g.append(c)
            for v in range(D-2*i+1):
                p[i+v] -= c * comb(D-2*i, v)
        assert not any(p) and all(c >= 0 for c in g) and g[0] > 0
        while not g[-1]:
            g.pop()
        return tuple(g)
    return gamma, len(above)

def sturm(g):
    P = Poly.from_list(g[::-1], t, domain=ZZ).sqf_part()
    seq = [P, P.diff()]
    while seq[-1].degree() > 0:
        A, B = seq[-2:]
        # Positive-leading divisor makes the pseudo-remainder a positive
        # multiple of the ordinary remainder, preserving the Sturm signs.
        C = -A.prem(B if B.LC() > 0 else -B)
        assert not C.is_zero
        seq.append(C.primitive()[1])
    def variations(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (P.degree(),
            variations([(-1)**p.degree()*p.LC() for p in seq]),
            variations([p.eval(0) for p in seq]),
            variations([p.LC() for p in seq]))

def sign_at(g, z):
    p, d = z.numerator, z.denominator
    v = sum(c*p**i*d**(len(g)-1-i) for i, c in enumerate(g))
    return (v > 0) - (v < 0)

def common_separators(rows):
    # Approximation proposes probes only; the returned certificate uses
    # exact signs, including the leading sign at -infinity.
    d = len(rows[0][0])-1
    cuts = []
    for i in range(d-1):
        lo = max(roots[i] for g, roots in rows)
        hi = min(roots[i+1] for g, roots in rows)
        if lo >= hi:
            return None
        mid = Fraction(float((lo+hi)/2))
        for bound in (1, 2, 4, 8, 16, 32, 64, 256, 4096, 10**8):
            z = mid.limit_denominator(bound)
            if lo < z < hi and all(sign_at(g, z) == (-1)**(d-1-i) for g, _ in rows):
                cuts.append(z)
                break
        else:
            return None
    assert all(x < y for x, y in zip(cuts, cuts[1:])) and cuts[-1] < 0
    return tuple(map(str, cuts))

groups = defaultdict(list)
total = failures = 0
for q, k in ((2, 3), (2, 2), (3, 3), (3, 2)):
    gamma, types = solver(q, k)
    hist = Counter()
    closest = None
    for a, b in product(range(5, 11), repeat=2):
        r = a+b-3
        if r < 9:
            continue
        g = gamma(a, b)
        d = len(g)-1
        s, vm, vz, vp = sturm(g)
        hist[d, s, vm, vz, vp] += 1
        total += 1
        if vm-vz != s:
            failures += 1
            print("COUNTEREXAMPLE", (q, k, a, b), "Gamma ascending", g,
                  "sqf degree and variations at -inf,0,+inf", (s, vm, vz, vp), flush=True)
            continue
        if (a, b) == (5, 7):
            print("rank-9 reference", (q, k, a, b), "Gamma ascending", g, flush=True)
        if s == d:
            rr = np.roots([c/max(g) for c in reversed(g)])
            if max(abs(rr.imag)) < 1e-8:
                roots = sorted(rr.real)
                groups[q, k, r].append((g, roots))
                gap = min((y-x)/abs(x) for x, y in zip(roots, roots[1:]))
                if closest is None or gap < closest[0]:
                    closest = (float(gap), a, b, g)
    print("field", (q, k), "intersection types", types,
          "histogram (deg,sqfdeg,V-,V0,V+):count", sorted(hist.items()), flush=True)
    if closest:
        gap, a, b, g = closest
        scale = gcd(*g)
        print("smallest approximate relative Gamma-root gap", gap, (q, k, a, b),
              "Gamma scale", scale, "primitive ascending", tuple(c//scale for c in g))
    for r in (9, 13, 17):
        rows = groups[q, k, r]
        if rows:
            print("field separators", (q, k, r), len(rows), common_separators(rows))
for r in range(9, 18):
    rows = [row for (_, _, R), vals in groups.items() if R == r for row in vals]
    if rows:
        print("across-field separators", r, len(rows), common_separators(rows))
print("TOTAL", total, "FAILURES", failures, flush=True)
```
