```python
from itertools import product, accumulate
from math import comb
from fractions import Fraction
import sympy as sp

t = sp.symbols("t")

def nr(k, i, j):
    if k:
        return 1 + (i > 0) + (j > 0)
    return min(3, min(2, i) + min(2, j))

def chow(m, a, b):
    cap = (m, a, b)
    types = list(product(*(range(n + 1) for n in cap)))
    rank = {v: sum(v) - 3 + nr(*(n - s for n, s in zip(cap, v))) for v in types}
    flats = []
    for v in types:
        c = tuple(n - s for n, s in zip(cap, v))
        flat = True
        cyclic = True
        for h in range(3):
            if c[h]:
                w, z = list(v), list(c)
                w[h] += 1
                z[h] -= 1
                flat &= rank[tuple(w)] > rank[v]
                cyclic &= nr(*z) == nr(*c)
        assert flat == cyclic
        if flat:
            flats.append(v)
    F = {}
    for v in flats:  # lex order extends inclusion
        r = rank[v]
        if r == 0:
            assert v == (0, 0, 0)
            F[v] = [1]
            continue
        diff = [0] * (r + 2)
        H = [0] * (r + 1) if v == cap else None
        for k, i, j in product(*(range(n + 1) for n in v)):
            u = (k, i, j)
            if u not in F:
                continue
            d = r - rank[u]
            assert d > 0
            c = (-1)**d * comb(v[0], k) * comb(v[1], i) * comb(v[2], j)
            for s, coef in enumerate(F[u]):
                w = c * coef
                diff[s] -= w
                diff[s + d + 1] += w
                if H is not None:
                    H[s + d] += w
        F[v] = list(accumulate(diff))[:-1]
        assert F[v] == F[v][::-1]
        if H is not None:
            H = [x + y for x, y in zip(H, F[v])]
    assert H.pop() == 0 and H == H[::-1]
    h = len(H) - 1
    rem = H[:]
    G = []
    for j in range(h // 2 + 1):
        g = rem[j]
        G.append(g)
        for k in range(h - 2*j + 1):
            rem[j + k] -= g * comb(h - 2*j, k)
    assert not any(rem)
    return len(flats), H, G

def sign(k):
    return int(k > 0) - int(k < 0)

def variations(s):
    s = [x for x in s if x]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    P = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
    Q = P.sqf_part()
    seq = [Q, Q.diff()]
    while seq[-1].degree() > 0:
        B = seq[-1] if seq[-1].LC() > 0 else -seq[-1]
        R = -seq[-2].prem(B)
        assert not R.is_zero
        seq.append(R.primitive()[1])
    inf = [sign(int(p.LC())) for p in seq]
    return Q.degree(), (variations([s * (-1)**p.degree() for s,p in zip(inf,seq)]),
                        variations([sign(int(p.nth(0))) for p in seq]), variations(inf))

def scaled_eval(g, p, q):
    v, power = g[-1], 1
    for c in reversed(g[:-1]):
        power *= q
        v = -p * v + c * power
    return v  # q^deg(G) G(-p/q)

rows = {}
for a, b in [(3,3), (3,5), (5,5)]:
    for m in (4,8,12,16,20,24):
        nf, H, G = chow(m, a, b)
        ds, V = sturm(G)
        rows[a,b,m] = G
        print((a,b,m), "flat types", nf, "sqf degree", ds, "V", V, "G", G, flush=True)
        if V[0]-V[1] != ds or (a,b,m) == (3,3,4):
            print("H ascending:", H, flush=True)

for denom in (1, 2, 4, 8, 16):
    mesh = [Fraction(2)**e * Fraction(denom + i, denom)
            for e in range(-48,11) for i in range(denom)]
    bins = {}
    for k,g in rows.items():
        vals = [g[0]] + [scaled_eval(g,z.numerator,z.denominator) for z in mesh] + [(-1)**(len(g)-1)*g[-1]]
        if 0 not in vals:
            bins[k] = [i for i in range(len(vals)-1) if sign(vals[i]) != sign(vals[i+1])]
    ok = [k for k,ix in bins.items() if len(ix) == len(rows[k])-1]
    print("common mesh subdivisions per octave", denom, "fully isolated", len(ok), "/18")
    if len(ok) == 18:
        used = sorted({i for ix in bins.values() for i in ix})
        print("occupied range of |t|:", 0 if used[0] == 0 else mesh[used[0]-1],
              "to", mesh[used[-1]] if used[-1] < len(mesh) else "infinity")
        print("largest case lower endpoints of isolating bins:",
              [str(mesh[i-1]) if i else '0' for i in bins[5,5,24]])
        break
```
