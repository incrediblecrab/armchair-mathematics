```python
from collections import defaultdict
from functools import cache
from math import comb
import sympy as sp

# Histogram order: ab, bc, ca, abc. Empty right vertices are implicit.
empty = (0, 0, 0, 0)
submasks = [[f for f in range(8) if (f & e) == f] for e in range(8)]

@cache
def corank(e, h):
    p, q, s, t = h
    a = p + bool(e & 1)
    b = q + bool(e & 2)
    c = s + bool(e & 4)
    degrees = (a+c+t, a+b+t, b+c+t)
    if 1 in degrees:
        return -1  # Not bridgeless.
    active = sum(d > 0 for d in degrees)
    return a+b+c+2*t-active+int(active > 0)  # |B| - |V| + c(B)

@cache
def subhistograms(h):
    # Coefficients of (1+A)^p (1+B)^q (1+C)^s (1+A+B+C+T)^t.
    if h == empty:
        return {empty: 1}
    i = next(i for i in range(4) if h[i])
    prev = list(h)
    prev[i] -= 1
    old = subhistograms(tuple(prev))
    out = defaultdict(int, old)  # The chosen right vertex becomes empty.
    for u, weight in old.items():
        for j in (range(4) if i == 3 else (i,)):
            v = list(u)
            v[j] += 1
            out[tuple(v)] += weight
    assert sum(out.values()) == 2**sum(h[:3]) * 5**h[3]
    return dict(out)

@cache
def chow(e, h):
    # H*_{F,E}, where E\F has state (e,h), and the number of flats >= F.
    r = corank(e, h)
    if r == 0:
        assert (e, h) == (0, empty)
        return (1,), 1
    assert r > 0
    levels = [[0] * max(1, j) for j in range(r)]
    flats = 1  # F itself.
    for f in submasks[e]:
        for u, weight in subhistograms(h).items():
            if (f, u) == (e, h):
                continue
            j = corank(f, u)
            if j < 0:
                continue
            assert j < r
            flats += weight
            child, _ = chow(f, u)
            for i, v in enumerate(child):
                levels[j][i] += weight * v

    # CH*=A, with A_d=(-x)^d and C_d=(-1)^d(1+x+...+x^d).
    result = [0]*r + [(-1)**r]
    for j, row in enumerate(levels):
        d = r-j
        for i, v in enumerate(row):
            a = (-1)**d * v
            for b in range(d+1):
                result[i+b] -= a
    assert result.pop() == 0
    assert result == result[::-1] and result[0] > 0
    return tuple(result), flats

def gamma(h):
    d = len(h)-1
    rem = list(h)
    g = []
    for i in range(d//2+1):
        a = rem[i]
        g.append(a)
        for j in range(d-2*i+1):
            rem[i+j] -= a*comb(d-2*i, j)
    assert not any(rem)
    return g

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

t = sp.Symbol("t")
print("n k rank flats degG degQ V(-inf) V(0) G[ascending]", flush=True)
for n in range(4, 9):
    for k in range(4):
        e, h = (1 << k)-1, (0, 0, 0, n)
        r = corank(e, h)
        assert r == 2*n+k-2
        H, flats = chow(e, h)
        g = gamma(H)
        P = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
        Q = P.exquo(P.gcd(P.diff()))
        sturm = Q.sturm()
        vm = variations(s.LC()*(-1)**s.degree() for s in sturm)
        vz = variations(s.eval(0) for s in sturm)
        assert g[0] > 0 and min(g) >= 0
        print(n, k, r, flats, P.degree(), Q.degree(), vm, vz, g, flush=True)
```
