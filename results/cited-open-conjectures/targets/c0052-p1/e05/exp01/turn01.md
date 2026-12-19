```python
from math import comb, gcd
from functools import cache
from collections import Counter

# Each exponent triple stores the coefficients of the A and B images separately.
@cache
def column(b, h):
    return comb(b + h, h), comb(b + h - 1, h - 1) if h else 0

def block(F, r):
    G = {}
    v = sum(next(iter(F)))
    for (x, y, z), (p, q) in F.items():
        for h in range(r + 1):
            X = x + r - 2*h
            if X < 0:
                continue
            a, u = column(X, h)
            for k in range(r - h + 1):
                l = r - h - k
                Y, Z = y + r - 2*k, z + r - 2*l
                if min(Y, Z) < 0:
                    continue
                b, w = column(Y, k)
                c, s = column(Z, l)
                det = a*b*c - a*w*s - b*u*s - c*u*w - 2*u*w*s
                assert det >= 0
                if det:
                    key = (X, Y, Z)
                    P, Q = G.get(key, (0, 0))
                    G[key] = P + det*p, Q + det*q
    # At (1,1,1) each base vertex contributes a Catalan forest series.
    for j in (0, 1):
        assert ((v + 2*r) * sum(c[j] for c in G.values())
                == v * comb(v + 2*r, r) * sum(c[j] for c in F.values()))
    assert all(G.get((x, z, y)) == val for (x, y, z), val in G.items())
    return G

start = {(0, 3, 1): (1, 0), (0, 1, 3): (1, 0), (2, 1, 1): (0, 1)}
root = {(1, 0, 0): (1, 0)}
for lam, check in [(3, block(root, 3)), (4, block(block(root, 2), 1))]:
    assert {key: c[0] for key, c in check.items()} == {
        key: p + lam*q for key, (p, q) in start.items()
    }

def primitive(a):
    g = gcd(*a)
    return [v // g for v in a] if g > 1 else a

def negative_remainder(a, b):
    # All rescalings are positive, so this is a signed Sturm chain.
    a = a[:]
    while len(a) >= len(b):
        k = len(a) - len(b)
        g = gcd(a[-1], b[-1])
        u = abs(b[-1]) // g
        w = (a[-1] // g) * (1 if b[-1] > 0 else -1)
        a = [u*v for v in a[:-1]]
        for j in range(len(b) - 1):
            a[k+j] -= w*b[j]
        while a and not a[-1]:
            a.pop()
    return primitive([-v for v in a])

def variations(vals):
    signs = [x > 0 for x in vals if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(a):
    f = primitive(a)
    g = primitive([j*f[j] for j in range(1, len(f))])
    chain = [f]
    while g:
        chain.append(g)
        if len(g) == 1:
            break
        f, g = g, negative_remainder(f, g)
    V = (variations([(-1)**(len(p)-1)*p[-1] for p in chain]),
         variations([p[0] for p in chain]),
         variations([p[-1] for p in chain]))
    return V, len(chain[-1]) - 1

def certify(a):
    assert a[0] > 0 and a[-1] > 0 and min(a) >= 0
    V, gcd_degree = sturm(a)
    if not gcd_degree:
        return V[0]-V[1], V[0]-V[1], [(1, V)]
    from sympy import Poly, symbols, ZZ
    t = symbols("t")
    factors = Poly.from_list(a[::-1], t, domain=ZZ).sqf_list()[1]
    distinct = with_mult = 0
    cert = []
    for factor, m in factors:
        W, gd = sturm([int(c) for c in reversed(factor.all_coeffs())])
        assert gd == 0
        distinct += W[0]-W[1]
        with_mult += m*(W[0]-W[1])
        cert.append((m, W))
    return distinct, with_mult, cert

def strip_minus_one(a):
    if (len(a)-1) % 2 == 0:
        return a
    b = [a[0]]
    for c in a[1:-1]:
        b.append(c-b[-1])
    assert b[-1] == a[-1]
    return b

def dyadic_sign(a, j, e):
    # Sign at -j/2**e, after multiplication by a positive denominator.
    v = a[-1]
    for k, c in enumerate(reversed(a[:-1]), 1):
        v = -j*v + (c << (e*k))
    return (v > 0) - (v < 0)

def common_separators(left, right):
    # A shared alternating sign sequence certifies the entire weight interval.
    # After removing the forced -1 for odd degree, reciprocity supplies the
    # other half of the roots. No numerical root approximations are used.
    h = (len(left)-1)//2
    a, b = strip_minus_one(left), strip_minus_one(right)
    prev = dyadic_sign(a, 1, 0)
    if not prev or dyadic_sign(b, 1, 0) != prev:
        return None
    for bits in (4, 7):
        pts = [(1, 0)]
        sign = prev
        for e in range(bits, bits+80):
            for j in range(2**bits-1, 2**(bits-1)-1, -1):
                if len(pts) == h and sign == -1:
                    return pts + [(0, 0)]
                if dyadic_sign(a, j, e) == -sign and dyadic_sign(b, j, e) == -sign:
                    pts.append((j, e))
                    sign = -sign
                    if len(pts) == h+1:
                        return pts
    return None

totals = Counter()
base = (2, 7, 4)
weights = [(5, 2), (3, 1), (7, 2), (4, 1), (9, 2)]
for rotation in range(3):
    word = base[rotation:] + base[:rotation]
    F, N = start, 3
    for k in range(1, 6):
        for r in word:
            F = block(F, r)
            N += r
        if k < 2:
            continue
        row = []
        for i in (0, 2, N//6):
            e, d = N % 2, N//2-i
            pairs = [F.get((2*i+1-e, 2*j+e, 2*(d-j)+e), (0, 0))
                     for j in range(d+1)]
            polys = [[den*p+num*q for p, q in pairs] for num, den in weights]
            full = 0
            for (num, den), a in zip(weights, polys):
                assert a == a[::-1]
                distinct, mult, cert = certify(a)
                actual = den == 1
                totals["tests"] += 1
                totals["actual_tests"] += actual
                totals["negative_mult"] += mult
                totals["actual_negative_mult"] += actual*mult
                totals["full_simple"] += distinct == d
                full += distinct == d
                if distinct != d:
                    print("EXCEPTION", "rotation", word, "k", k, "i", i,
                          "weight", (num, den), "actual_word",
                          ((((3,) if num == 3 else (2, 1)) + word*k) if actual else None),
                          "coefficients_ascending_scaled_by", den, a,
                          "degree", d, "negative_distinct", distinct, "negative_mult", mult,
                          "squarefree_factor_multiplicities_and_variations", cert, flush=True)
                if (rotation, k, i, num, den) == (0, 2, N//6, 3, 1):
                    print("EXAMPLE", (3,)+word*k, "i", i, "coefficients_ascending", a,
                          "factor_multiplicities_and_variations", cert, flush=True)
            pts = common_separators(polys[0], polys[-1])
            totals["whole_interval_certificates"] += pts is not None
            if (rotation, k, i) == (0, 2, N//6):
                print("EXAMPLE interval separators -j/2**e:", pts, flush=True)
            row.append((i, d, full, pts is not None))
        print("rotation", word, "k", k, "N", N,
              "(i, degree, full_simple_out_of_5, whole_interval)", row, flush=True)
print("TOTALS", dict(totals), flush=True)
```
