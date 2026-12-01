```python
from functools import cache
from math import comb
import sympy as sp

t = sp.symbols("t")

def assemble(rank, proper, augmented):
    # Combining 4.6 and 4.7 drops only the last power in each geometric sum.
    p = [0] * (rank + int(augmented))
    for q, count, F in proper:
        g = rank - q
        assert g > 0 and len(F) == q + 1
        for j, v in enumerate(F):
            w = (-1)**(g + 1) * count * v
            for i in range(g + int(augmented)):
                p[j + i] += w
    assert p == p[::-1]
    return tuple(p)

@cache
def boolean(q):
    if q == 0:
        return (1,)
    return assemble(q, [(j, comb(q, j), boolean(j)) for j in range(q)], True)

@cache
def full_legs(m):
    # A proper flat is either a partial transversal or a union of fewer full legs.
    flats = [(j, comb(m, j) * 2**j, boolean(j)) for j in range(m + 1)]
    flats += [(j + 1, comb(m, j), full_legs(j)) for j in range(1, m)]
    return assemble(m + 1, flats, True)

@cache
def eulerian(n):
    if n == 1:
        return (1,)
    prev = (0,) + eulerian(n - 1) + (0,)
    return tuple((j+1)*prev[j+1] + (n-j)*prev[j] for j in range(n))

def gamma(h):
    p = list(h)
    n = len(p) - 1
    coeff = []
    for j in range(n // 2 + 1):
        v = p[j]
        coeff.append(v)
        for i in range(n - 2*j + 1):
            p[j+i] -= v * comb(n - 2*j, i)
    assert not any(p)
    return sp.Poly.from_list(coeff[::-1], gens=t, domain=sp.ZZ)

def isolate(p):
    iv = p.intervals(eps=sp.Rational(1, 2**64))
    assert len(iv) == p.degree() and all(m == 1 and b < 0 for (a,b),m in iv)
    return [ab for ab, m in iv]

def joint_cuts(rows):
    d = rows[0][0].degree()
    cuts = []
    for j in reversed(range(d - 1)):
        lo = max(iv[j][1] for p, iv in rows)
        hi = min(iv[j+1][0] for p, iv in rows)
        if not lo < hi:
            return None
        dyadics = [-sp.Integer(2)**e for e in range(-80,81) if lo < -sp.Integer(2)**e < hi]
        if dyadics:
            c = dyadics[len(dyadics)//2]
        else:
            den = 1
            while sp.floor(lo*den) + 1 >= hi*den:
                den *= 2
            c = (sp.floor(lo*den) + 1)/den
        cuts.append(c)
    for p, _ in rows:
        assert p.LC() > 0 and p.eval(0) > 0
        assert all((-1)**i * p.eval(c) > 0 for i,c in enumerate(cuts,1))
    return cuts

rows = {}
for r in range(7,19):
    circuit = assemble(r-1, [(j, comb(r,j), boolean(j)) for j in range(r-1)], True)
    delta = tuple(r*a-b for a,b in zip(boolean(r-1), circuit))
    assert delta == eulerian(r)
    flats = [(j, comb(r,j)*2**j, boolean(j)) for j in range(r-1)]
    flats += [(j+1, comb(r,j), full_legs(j)) for j in range(1,r-1)]
    flats += [(r-1, 2**(r-1), circuit)]
    h = assemble(r, flats, False)
    assert h[0] == (r-1)*(2**(r-1)-1)
    p, e = gamma(h), gamma(delta)
    a, b = isolate(p), isolate(e)
    d = (r - 1)//2
    assert p.degree() == e.degree() == d
    interlace = (all(a[i][1] < b[i][0] for i in range(d))
                 and all(b[i][1] < a[i+1][0] for i in range(d-1)))
    rows[r] = [(p,a),(e,b)]
    print("r", r, "base[i] < Eulerian[i] < base[i+1]:", interlace,
          "all k >= 0 cuts:", joint_cuts(rows[r]))
    if r == 7:
        print("r=7 H*_0 ascending:", h, "; increment:", delta)
for r in range(7,19,2):
    print("Joint all-k cuts", r, r+1, joint_cuts(rows[r]+rows[r+1]))
```
