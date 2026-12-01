```python
from itertools import product, accumulate
from math import comb, prod, factorial
import sympy as S

m, t, x = S.symbols("m t x")
Z = S.Poly(m, m, domain=S.QQ)

def chow(ranks, sizes):
    F = {}
    for a in product(*(range(r + 1) for r in ranks)):
        h = sum(a)
        if not h:
            F[a] = [1]
            continue
        choices = [
            [comb(N if u == r else u, j) if j < u else 1 for j in range(u + 1)]
            for u, r, N in zip(a, ranks, sizes)
        ]
        delta = [0] * (h + 2)
        top = a == ranks
        if top:
            H = [0] * (h + 1)
        for b in product(*(range(u + 1) for u in a)):
            if a == b:
                continue
            g = h - sum(b)
            w = (-1)**g * prod(c[j] for c, j in zip(choices, b))
            for i, v in enumerate(F[b]):
                wv = w * v
                delta[i] -= wv
                delta[i + g + 1] += wv
                if top:
                    H[i + g] += wv
        F[a] = list(accumulate(delta[:-1]))
        if top:
            H = [u + v for u, v in zip(H, F[a])]
    assert H.pop() == 0 and H == H[::-1]
    assert H[0] == prod(comb(N - 1, r - 1) for r, N in zip(ranks, sizes))
    return H

def gamma(H):
    h = len(H) - 1
    R, G = H[:], []
    for i in range(h // 2 + 1):
        v = R[i]
        G.append(v)
        for j in range(h - 2*i + 1):
            R[i+j] -= v * comb(h - 2*i, j)
    assert not any(R)
    return G

def interpolate(vals, start):
    vals, coeff = list(vals), []
    for i in range(len(vals)):
        coeff.append(S.Rational(vals[0], factorial(i)))
        vals = [v-u for u, v in zip(vals, vals[1:])]
    p = Z * 0
    for i in reversed(range(len(coeff))):
        p = p * (Z - (start+i)) + coeff[i]
    return p

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    p = p.to_field().sqf_part()
    seq = p.sturm()
    return (p.degree(),
            variations([S.sign(a.LC()) * (-1)**a.degree() for a in seq]),
            variations([S.sign(a.TC()) for a in seq]),
            variations([S.sign(a.LC()) for a in seq]))

def disc_poly(cs):
    d = len(cs) - 1
    bound = (2*d-2) * max(c.degree() for c in cs)
    start = 3
    while any(cs[-1].eval(j) == 0 for j in range(start, start+bound+1)):
        start += 1
    def at(j):
        return S.Poly.from_list([c.eval(j) for c in cs[::-1]], t,
                                domain=S.ZZ).discriminant()
    p = interpolate([at(j) for j in range(start, start+bound+1)], start)
    check = start+bound+1
    while not cs[-1].eval(check):
        check += 1
    assert p.eval(check) == at(check)
    return p

def parameter_samples(p):
    low, regular, exceptional = 3, [], []
    for (a, b), _ in p.intervals(inf=3, eps=S.Rational(1, 32)):
        while a < b and S.ceiling(a) <= S.floor(b):
            q = int(S.ceiling(a))
            if p.eval(q) == 0:
                a = b = S.Integer(q)
                break
            a, b = p.refine_root(a, b, eps=(b-a)/4)
        if a == b and a.is_Integer:
            q = int(a)
            if low < q:
                regular.append(low)
            exceptional.append(q)
            low = q+1
        else:
            q = int(S.floor(a))
            if low <= q:
                regular.append(low)
            low = max(low, q+1)
    return regular+[low], exceptional

for k, s, growing in product((2, 3), (2, 4), (False, True)):
    ranks = (3,)*k + (s,)
    h = sum(ranks)-1
    D = 2*k + (s-1 if growing else 0)
    def sizes(j):
        return (j,)*k + (2*j if growing else s+1,)
    rows = [gamma(chow(ranks, sizes(j))) for j in range(3, 3+D+2)]
    cs = [interpolate(col[:-1], 3) for col in zip(*rows)]
    assert [c.eval(4+D) for c in cs] == rows[-1]
    G = S.Poly(sum(c.as_expr()*t**i for i, c in enumerate(cs)), t, m, domain=S.QQ)
    factors = G.factor_list()[1]
    print("\nFAMILY", (k, s, "2m" if growing else "s+1"),
          "degrees(t,m)", (G.degree(t), G.degree(m)),
          "G(3) ascending", rows[0], flush=True)

    projection = []
    tfactors = []
    for f, e in factors:
        f = f.clear_denoms(convert=True)[1].primitive()[1]
        if f.degree(t) == 0:
            projection.append(("content", S.Poly(f.as_expr(), m)))
            print(" parameter factor:", f.as_expr(), "multiplicity", e)
            continue
        p = S.Poly(f.as_expr(), t)
        c = [S.Poly(p.nth(i), m, domain=S.ZZ) for i in range(p.degree()+1)]
        print(" t-factor bidegree, multiplicity:", (p.degree(), f.degree(m)), e)
        for other in tfactors:
            projection.append(("resultant", S.Poly(p.resultant(other), m)))
        tfactors.append(p)
        projection.extend([("LC", c[-1]), ("TC", c[0]), ("disc", disc_poly(c))])

    barriers = S.Poly(1, m, domain=S.QQ)
    for name, p in projection:
        assert not p.is_zero
        b = p.to_field().sqf_part()
        barriers = barriers.lcm(b)
        boxes = b.intervals(eps=S.Rational(1, 32)) if b.degree() else []
        relevant = [(u, v) for (u, v), _ in boxes if v >= 3]
        print(" ", name, "degree", p.degree(), "distinct real zeros", len(boxes),
              "rightmost box", boxes[-1][0] if boxes else None,
              "boxes meeting [3,inf)", relevant,
              "shift(3) coefficients strictly one sign",
              all(v > 0 for v in p.shift(3).all_coeffs()) or
              all(v < 0 for v in p.shift(3).all_coeffs()), flush=True)
    regular, exceptional = parameter_samples(barriers)
    print(" regular and exceptional integer samples:", regular, exceptional)
    for j in sorted(regular + exceptional):
        gj = S.Poly.from_list([c.eval(j) for c in cs[::-1]], t, domain=S.QQ)
        Hj = S.Poly(sum(gj.nth(i)*x**i*(1+x)**(h-2*i)
                        for i in range(gj.degree()+1)), x, domain=S.QQ)
        assert list(reversed(Hj.all_coeffs())) == chow(ranks, sizes(j))
        gs, hs = sturm(gj), sturm(Hj)
        print("  m", j, "Sturm (sqf degree,V-,V0,V+) G,H*:", gs, hs)
        if hs[1]-hs[2] != hs[0] and Hj.TC() != 0:
            print("  FAILURE exact H*:", Hj.as_expr(), flush=True)
    lim = S.Poly.from_list([c.nth(G.degree(m)) for c in cs[::-1]], t)
    lim = lim.clear_denoms(convert=True)[1].primitive()[1]
    print(" leading-m gamma, primitive, ascending:", lim.all_coeffs()[::-1],
          "Sturm:", sturm(lim), "value at limiting component root -1:", lim.eval(-1),
          flush=True)
```
