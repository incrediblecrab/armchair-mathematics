```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate
from math import comb, factorial, gcd, prod
import sympy as sp

t, k = sp.symbols("t k")
A = (1, 1, 1, 2, 4, 5, 1)
B = (1, 4, 1, 1, 6, 1, 1)

@cache
def run(a):
    return prod(Q(v, s) for v, s in zip(a, accumulate(a)))

@cache
def row(a):
    r = len(a)
    exact = {}
    g = [0] * ((r - 1) // 2 + 1)
    for s in range(1 << (r - 2)):
        if s & (s << 1):
            continue
        b = [0] + [i + 1 for i in range(r - 2) if s >> i & 1] + [r]
        p = prod(run(a[i:j]) for i, j in zip(b, b[1:]))
        exact[s] = p - sum(v for u, v in exact.items() if u & s == u)
        assert exact[s] > 0
        g[s.bit_count()] += exact[s]
    return tuple(g)

def polynomial(coeff):
    return sp.Poly.from_list(list(reversed(coeff)), t, domain=sp.QQ)

def variations(p):
    seq = p.sqf_part().sturm()
    def V(xs):
        a = [sp.sign(s) for s in xs if s != 0]
        return sum(u != v for u, v in zip(a, a[1:]))
    return (V(q.LC() * (-1)**q.degree() for q in seq),
            V(q.eval(0) for q in seq), V(q.LC() for q in seq))

def simplest(lo, hi):
    for den in range(1, 100000):
        z = Q((lo * den).__floor__() + 1, den)
        if z < hi:
            return z
    return (lo + hi) / 2

prim = []
for a in (A, B):
    g = row(a)
    scaled = tuple(int(v * factorial(sum(a))) for v in g)
    unit = gcd(*scaled)
    u = tuple(v // unit for v in scaled)
    prim.append(polynomial(u))
    print("flag", a, "W =", str(Q(unit, factorial(sum(a)))), "*", u,
          "# roots in (-1/23,0) =", prim[-1].count_roots(-sp.Rational(1,23), 0))

mix = prim[0].as_expr() + k * prim[1].as_expr()
disc = sp.Poly(sp.discriminant(mix, t), k)
boxes = [tuple(Q(v) for v in pair) for pair, m in
         disc.intervals(eps=sp.Rational(1,10**9)) if pair[0] > 0]
for left, right in zip(boxes, boxes[1:]):
    v = simplest(left[1], right[0])
    if disc.eval(v) < 0:
        q = sp.Poly(mix.subs(k, v) * v.denominator, t).primitive()[1]
        print("formal mixture only: primitive A +", str(v), "* primitive B;",
              "integer primitive in ascending order", q.all_coeffs()[::-1],
              "discriminant", q.discriminant())
        break

def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def nested(a):
    n, r = sum(a), len(a)
    E = (1 << n) - 1
    prefixes = [0] + [(1 << j) - 1 for j in accumulate(a)]
    rank = [min(j + (s & ~p).bit_count() for j, p in enumerate(prefixes))
            for s in range(E + 1)]
    closure = [s | sum(b for b in bits(E ^ s) if rank[s | b] == rank[s])
               for s in range(E + 1)]
    flats = [s for s in range(E + 1) if closure[s] == s]
    cat = {s: Counter() for s in flats}
    cat[0][()] = 1
    for s in flats:
        for f in {closure[s | b] for b in bits(E ^ s)}:
            assert rank[f] == rank[s] + 1
            delta = ((f ^ s).bit_count(),)
            for u, mult in cat[s].items():
                cat[f][u + delta] += mult
    assert cat[E][a] > 0
    gam = [sum(mult * row(u)[j] for u, mult in cat[E].items())
           for j in range((r-1)//2 + 1)]
    assert all(v.denominator == 1 for v in gam)
    gam = list(map(int, gam))
    H = [sum(c * comb(r-1-2*j, i-j) for j, c in enumerate(gam)
             if 0 <= i-j <= r-1-2*j) for i in range(r)]

    # Independent check using Propositions 4.6 and 4.7, without flag labels.
    aug = {0: [1]}
    for f in flats[1:]:
        h = rank[f]
        z = [0] * (h + 1)
        s = f
        while s:
            s = (s - 1) & f
            if s in aug:
                gap = h - rank[s]
                sign = -(-1)**gap
                for i, c in enumerate(aug[s]):
                    for j in range(gap + 1):
                        z[i+j] += sign * c
        aug[f] = z
    chk = [0] * (r + 1)
    for s in flats:
        gap = r - rank[s]
        for j, c in enumerate(aug[s]):
            chk[j+gap] += (-1)**gap * c
    assert chk == H + [0]
    p = polynomial(gam)
    print("nested", a, "flats by rank",
          tuple(sum(rank[f] == j for f in flats) for j in range(r+1)),
          "flags", sum(cat[E].values()), "types", len(cat[E]),
          "flags of witness type", cat[E][a], flush=True)
    print("G ascending", gam, "H* ascending", H, "squarefree degree",
          p.sqf_part().degree(), "Sturm V(-inf,0,+inf)", variations(p),
          "G(-1/22), G(-2/3)", p.eval(-sp.Rational(1,22)),
          p.eval(-sp.Rational(2,3)), flush=True)

for a in (A, B):
    nested(a)
```
