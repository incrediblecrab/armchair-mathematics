```python
from math import comb, factorial
from functools import lru_cache
import sympy as sp

X, t = sp.symbols("X t")  # X = n - 7

@lru_cache(maxsize=16384)
def column(b, h):
    return comb(b + h, h), comb(b + h - 1, h - 1) if h else 0

def transition(a, b, r):
    k = tuple(ai + r - bi for ai, bi in zip(a, b))
    if any(v < 0 or v % 2 for v in k):
        return 0
    (A, a1), (B, b1), (C, c1) = (
        column(bi, v // 2) for bi, v in zip(b, k)
    )
    return A*B*C - A*b1*c1 - a1*B*c1 - a1*b1*C - 2*a1*b1*c1

def slice_at(n, reverse):
    q = 2*n + 1
    blocks = (2*q, 4*q, q) if reverse else (q, 4*q, 2*q)
    f = {(1, 0, 0): 1}
    N = 0
    for step, r in enumerate(blocks):
        N += r
        nxt = {}
        for v in ([7] if step == 2 else range(min(7, (N+1)//2) + 1)):
            for y in range(N % 2, 2*v + 1, 2):
                b = (N + 1 - 2*v, y, 2*v - y)
                val = sum(w*transition(a, b, r) for a, w in f.items())
                assert val >= 0
                if val:
                    nxt[b] = val
        f = nxt
    i = (N-1)//2 - 6
    row = tuple(f.get((2*i, 2*j+1, 13-2*j), 0) for j in range(7))
    assert row == row[::-1]
    return row

def gamma(row):
    a, b, c, e = row[:4]
    B = b - 6*a
    C = c - 15*a - 4*B
    D = e - 20*a - 6*B - 2*C
    g = (a, B, C, D)
    assert all(row[j] == sum(g[k]*comb(6-2*k, j-k)
                             for k in range(4) if 0 <= j-k <= 6-2*k)
               for j in range(7))
    return g

def disc(g):
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def sturm(row):
    P = sp.Poly.from_list(row[::-1], t, domain=sp.QQ)
    F = P.sqf_part()
    chain = F.sturm()
    def variations(signs):
        s = [x for x in signs if x]
        return sum(a != b for a, b in zip(s, s[1:]))
    vminus = variations([sp.sign(h.LC()) * (-1)**h.degree() for h in chain])
    vplus = variations([sp.sign(h.LC()) for h in chain])
    return F.degree(), vminus, vplus, vminus-vplus

scale = factorial(49)
def interpolated_scaled(values):
    assert len(values) == 50
    result = sp.Poly(0, X, domain=sp.ZZ)
    basis = sp.Poly(1, X, domain=sp.ZZ)
    for k in range(50):
        result += basis.mul_ground(values[0]*(scale//factorial(k)))
        values = [b-a for a, b in zip(values, values[1:])]
        basis *= sp.Poly(X-k, X, domain=sp.ZZ)
    return result

def sign_profile(P):
    coeff = list(reversed(P.all_coeffs()))
    signs = [sp.sign(c) for c in coeff if c]
    return (P.degree(), sum(c > 0 for c in map(int, coeff)),
            coeff.count(0), sum(c < 0 for c in map(int, coeff)),
            sum(a != b for a, b in zip(signs, signs[1:])))

for rev in (False, True):
    print("ORDER", "(2q,4q,q)" if rev else "(q,4q,2q)", flush=True)
    rows = {n: slice_at(n, rev) for n in range(1, 59)}
    gs = {n: gamma(row) for n, row in rows.items()}
    for n in range(1, 7):
        print("small", n, "min gamma", min(gs[n]), "disc", disc(gs[n]),
              "Sturm (sqf degree,V-,V+,count)", sturm(rows[n]))
    print("n=1 ascending slice", rows[1], flush=True)

    G = [interpolated_scaled([gs[n][j] for n in range(7, 57)]) for j in range(4)]
    for n in (57, 58):
        assert [p.eval(n-7) for p in G] == [scale*c for c in gs[n]]
    D = disc(G)
    assert D.eval(0) == scale**4 * disc(gs[7])
    print("n=7 unscaled disc", disc(gs[7]))
    print("shifted power coefficient profiles: (degree,positive,zero,negative,variations)")
    for name, P in zip(("g0", "g1", "g2", "g3", "disc"), G+[D]):
        print(name, sign_profile(P), flush=True)

    # Descartes isolates the empty root set immediately if variations=0.
    # Otherwise isolate only on the part of the real line used by the tail.
    for name, P in (("g0", G[0]), ("g3", G[3]), ("disc", D)):
        if P.is_zero:
            print("IDENTICALLY ZERO", name)
            continue
        if P.eval(0) > 0 and sign_profile(P)[-1] == 0:
            print(name, "no zeros on X>=0; positive there")
            continue
        intervals = P.primitive()[1].intervals(inf=0, eps=sp.Rational(1, 8))
        print(name, "isolating intervals in X>=0", intervals, flush=True)
        probes = {0}
        for (lo, hi), mult in intervals:
            probes.update(range(max(0, int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
        for x in sorted(probes):
            if P.eval(x) <= 0:
                n = x + 7
                row = slice_at(n, rev)
                print("exception/sign interval", name, "n", n, "slice", row,
                      "gamma", gamma(row), "Sturm", sturm(row), flush=True)
```
