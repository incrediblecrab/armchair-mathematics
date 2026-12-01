```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
from sympy import Poly, symbols

z = symbols("z")

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def component(d, e, f, q):
    if not e:
        return [(k, gaussian(d, k, q)) for k in range(d+1)] if not f else []
    if f:
        return [(k, gaussian(d-1, k-1, q)) for k in range(1, d+1)]
    return [(k, q**k * gaussian(d-1, k, q)) for k in range(d)]

def tables(q):
    @cache
    def children(i, j, e):
        return [(k, l, f, u*v)
                for f in range(e+1)
                for k, u in component(i, e, f, 2)
                for l, v in component(j, e, f, q)
                if (k, l, f) != (i, j, e)]

    @cache
    def FH(i, j, e, delete=False):
        r = i+j-e
        if r == 0:
            return (1,), (1,)
        F, correction = [0]*(r+1), [0]*(r+1)
        for k, l, f, count in children(i, j, e):
            # In the deletion lattice only the atom p disappears: every
            # larger flat containing p has a full line through p spanning it
            # back from the remaining points on that line.
            if delete and (k, l, f) == (1, 1, 1):
                continue
            d = r-(k+l-f)
            signed = count if d % 2 == 0 else -count
            for t, coeff in enumerate(FH(k, l, f, delete)[0]):
                v = signed*coeff
                for m in range(t, t+d+1):
                    F[m] -= v
                correction[t+d] += v
        H = [u+v for u, v in zip(F, correction)]
        assert H.pop() == 0 and H == H[::-1]
        return tuple(F), tuple(H)
    return FH

def gamma(h):
    n = len(h)-1
    residual = list(h)
    g = []
    for k in range(n//2+1):
        g.append(residual[k])
        for j in range(n-2*k+1):
            residual[k+j] -= g[k]*comb(n-2*k, j)
    assert not any(residual)
    return g

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    G = Poly.from_list(g[::-1], z, domain="ZZ")
    W = G.exquo(G.gcd(G.diff())).primitive()[1].to_field()
    seq = [W]
    if W.degree():
        seq.append(W.diff())
        while True:
            R = -seq[-2].rem(seq[-1])
            if R.is_zero:
                break
            # Remove only positive factors, preserving Sturm signs.
            seq.append(R.clear_denoms(convert=True)[1].primitive()[1].to_field())
    return (G.degree(), W.degree(),
            variations([(-1)**p.degree()*p.LC() for p in seq]),
            variations([p.TC() for p in seq]),
            variations([p.LC() for p in seq]))

hist = Counter()
for s in range(1, 9):
    q = 2**s
    FH = tables(q)
    largest_share = (Fraction(0), ())
    for a in range(3, 8):
        for b in range(3, 8):
            P = FH(a, b, 1)[1]
            # [p,top] is the product of two ordinary subspace lattices.
            Q = FH(a-1, b-1, 0)[1]
            sub = [u+v for u, v in zip((0,)+Q, Q+(0,))]
            h = tuple(u-v for u, v in zip(P, sub))
            assert h == FH(a, b, 1, True)[1]
            assert P[0] == 2**comb(a, 2)*q**comb(b, 2)
            assert Q[0] == 2**comb(a-1, 2)*q**comb(b-1, 2)
            g = gamma(h)
            assert g[0] > 0 and min(g) >= 0
            dg, dw, vm, v0, vp = sturm(g)
            hist[dg, dw, vm, v0, vp] += 1
            if vm-vp < dw or v0-vp > 0:
                x = symbols("x")
                print("HIT (a,b,s):", (a,b,s), "rank:", a+b-1)
                print("H* =", Poly.from_list(list(h[::-1]), x).as_expr())
                print("gamma ascending:", g, "deg W:", dw, "V(-inf,0,+inf):", (vm,v0,vp))
                raise SystemExit
            if (a,b,s) in [(3,3,1), (3,3,2), (3,3,8)]:
                print("sample", (a,b,s), "H* ascending", h, "gamma ascending", g,
                      "V(-inf,0,+inf)", (vm,v0,vp))
            for k, (u,v) in enumerate(zip(sub, P)):
                ratio = Fraction(u,v)
                if ratio > largest_share[0]:
                    largest_share = (ratio, (a,b,k))
    print("s =", s, "max coefficient ratio [(1+x)H*(P/p)]/H*(P):",
          str(largest_share[0]), "at (a,b,k)", largest_share[1], flush=True)
print("Histogram (deg G, deg W, V(-inf), V(0), V(+inf)) -> count:", sorted(hist.items()))
print("Completed", sum(hist.values()), "parameter triples")
```
