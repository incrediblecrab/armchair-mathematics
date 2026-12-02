```python
from itertools import product
from math import comb
import sympy as sp

seed = (5, 5, 5, 6)
sizes = [seed] + [tuple(v * (2 if i == j else 1) for i, v in enumerate(seed))
                  for j in range(4)]
corners = list(product((0, 1), (1, 2)))
C = [[comb(i, j) for j in range(i + 1)] for i in range(13)]
zero = (0, 0, 0, 0)
y = sp.Symbol("y")

def rank_table(n, delta, b):
    p = []
    for J in range(16):
        k = J.bit_count()
        v = (0 if k == 0 else 2 if k == 1 else
             4 - delta if J == 3 else 4 if J == 12 or k >= 3 else 3)
        slots = sum(s for i, s in enumerate((3, 3, 3, 4)) if J & (1 << i))
        slots -= sum(w for edge, w in zip((3, 6, 12, 9), (1, b, 1, 1))
                     if (J & edge) == edge)
        p.append(v + slots)
    assert p[0] == 0
    assert all(p[i] <= p[i | j] and p[i] + p[j] >= p[i | j] + p[i & j]
               for i in range(16) for j in range(16))
    outside = [tuple(i for i in range(4) if not (J >> i) & 1) for J in range(16)]
    r = {a: min(12, min(pj + sum(a[i] for i in out)
                        for pj, out in zip(p, outside)))
         for a in product(*(range(k + 1) for k in n))}
    assert r[n] == 12 and r[zero] == 0
    return r

def multiplicity(c, z):
    return C[c[0]][z[0]] * C[c[1]][z[1]] * C[c[2]][z[2]] * C[c[3]][z[3]]

def constant(n, r):
    # Group the alternating subset sum for mu(bottom,top) by count vector.
    return sum((-1)**sum(a) * multiplicity(n, a) for a, h in r.items() if h == 12)

tables = {corner: rank_table(seed, *corner) for corner in corners}
base = {corner: constant(seed, r) for corner, r in tables.items()}
mixed0 = base[1, 2] - base[0, 2] - base[1, 1] + base[0, 1]
print("Seed H*(0):", base, "mixed difference:", mixed0, flush=True)
assert mixed0 == 540

def dual_chow(n, r):
    flats = [a for a, h in r.items()
             if all(r[a[:i] + (a[i] + 1,) + a[i+1:]] > h
                    for i in range(4) if a[i] < n[i])]
    F = {zero: [1]}
    for c in sorted(flats, key=r.__getitem__):
        if c == zero:
            continue
        h = r[c]
        sums = [[0] * (k + 1) for k in range(h)]
        for z in product(*(range(k + 1) for k in c)):
            f = F.get(z)
            if f is None:
                continue
            row = sums[r[z]]
            m = multiplicity(c, z)
            for i, v in enumerate(f):
                row[i] += m * v
        # F^{-1}_{zc}=(-1)^d [d+1]_x by Prop. 4.6. At top,
        # H*=F*(zeta^rev)^sgn replaces [d+1]_x by [d]_x.
        top = c == n
        poly = [0] * (h + 1 - top)
        for k, row in enumerate(sums):
            d = h - k
            sign = (-1)**(d + 1)
            for i, v in enumerate(row):
                for j in range(d + 1 - top):
                    poly[i + j] += sign * v
        if top:
            assert poly == poly[::-1] and poly[0] == constant(n, r)
            return poly, len(flats)
        F[c] = poly
    raise AssertionError("top missing")

def gamma(h):
    d = len(h) - 1
    rem = h.copy()
    g = []
    for i in range(d // 2 + 1):
        a = rem[i]
        g.append(a)
        for j in range(d - 2*i + 1):
            rem[i+j] -= a * comb(d - 2*i, j)
    assert not any(rem)
    return g

def variations(values):
    signs = [sp.sign(v) for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

results = {}
for n in sizes:
    for corner in corners:
        r = tables[corner] if n == seed else rank_table(n, *corner)
        h, nf = dual_chow(n, r)
        g = gamma(h)
        P = sp.Poly.from_list(g[::-1], y, domain=sp.QQ)
        st = P.sturm()
        V = (variations([q.LC() * (-1)**q.degree() for q in st]),
             variations([q.eval(0) for q in st]),
             variations([q.LC() for q in st]))
        print(n, corner, "flat types", nf, "gamma ascending", g,
              "squarefree degree", P.sqf_part().degree(), "Sturm(-inf,0,+inf)", V,
              flush=True)
        results[n, corner] = g
    mix = [d - c - b + a for a, b, c, d in zip(*(results[n, t] for t in corners))]
    print("mixed gamma at", n, mix, flush=True)

def dyadic_sign(g, e):
    num, den = -(1 << max(-e, 0)), 1 << max(e, 0)
    v = sum(a * num**i * den**(len(g)-1-i) for i, a in enumerate(g))
    return (v > 0) - (v < 0)

print("Common probe signs at y=-2^(-e):")
for e in range(20, -5, -1):
    signs = sorted({dyadic_sign(g, e) for g in results.values()})
    print(e, signs)
```
