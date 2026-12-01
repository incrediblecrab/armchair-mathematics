```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb
from collections import Counter
import sympy as s

q = s.Symbol("q")
Q = s.Poly(q, q, domain=s.ZZ)
Z, I = Q*0, Q**0

@cache
def gaussian(n, k):
    if k == 0 or k == n:
        return I
    return gaussian(n-1, k) + Q**(n-k)*gaussian(n-1, k-1)

@cache
def chow(c, ds):
    r = c + sum(ds)
    if r == 0:
        return (I,), (I,)
    F = [Z]*(r+1)
    correction = [Z]*(r+1)
    for hs in product(*(range(d+1) for d in ds)):
        h = sum(hs)
        B = I
        for d, j in zip(ds, hs):
            B *= gaussian(d, j)
        sub = tuple(sorted(j for j in hs if j))
        for e in range(c+1):
            k = r-e-h
            if not k or (e and not h):
                continue
            N = B*gaussian(c, e)*Q**((c-e)*h)
            signed = N if k % 2 else -N
            for j, v in enumerate(chow(e, sub)[0]):
                w = signed*v
                for i in range(k+1):
                    F[j+i] += w
                correction[j+k] -= w
    H = [f+a for f, a in zip(F, correction)]
    assert H.pop().is_zero and H == H[::-1] and F == F[::-1]
    return tuple(F), tuple(H)

def gamma(H):
    n = len(H)-1
    R = list(H)
    G = []
    for j in range(n//2+1):
        a = R[j]
        G.append(a)
        for i in range(n-2*j+1):
            R[j+i] -= comb(n-2*j, i)*a
    assert all(v.is_zero for v in R)
    return G

def discriminant(G):
    a, b, c = G[:3]
    if len(G) == 3:
        return b*b - 4*a*c
    d = G[3]
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def at2(polys):
    return tuple(int(f.eval(2)) for f in polys)

def binary_direct(c, ds):
    # Enumerate actual vector spans, not types, and use the Mobius chain formula (4.1).
    points = []
    offset = c
    for d in ds:
        points.extend((u << offset) | v for u in range(1, 1 << d) for v in range(1 << c))
        offset += d
    bottom = frozenset([0])
    spaces, seen = [bottom], {bottom}
    for V in spaces:
        for p in points:
            if p not in V:
                W = V.union(p ^ z for z in V)
                if W not in seen:
                    seen.add(W)
                    spaces.append(W)
    spaces.sort(key=len)
    rank = lambda V: len(V).bit_length()-1
    H = {bottom: (1,)}
    for W in spaces[1:]:
        r = rank(W)
        below = [V for V in spaces if V < W]
        mu = {W: 1}
        for V in reversed(below):
            mu[V] = -sum(a for U, a in mu.items() if V < U)
        coeff = [(-1)**r*mu[bottom]] + [0]*(r-1)
        for V in below:
            k = r-rank(V)
            a = (-1)**k*mu[V]
            assert a >= 0
            for i in range(1, k):
                for j, v in enumerate(H[V]):
                    coeff[i+j] += a*v
        H[W] = tuple(coeff)
    exact = H[spaces[-1]]
    assert exact == at2(chow(c, ds)[1])
    print("binary (4.1) check", (c, ds), "flats by rank",
          tuple(Counter(map(rank, spaces))[i] for i in range(offset+1)), "H", exact)

patterns = sorted((c+sum(ds), c, ds)
                  for m in (2, 3) for c in range(2, 5)
                  for ds in combinations_with_replacement(range(1, 4), m)
                  if 5 <= c+sum(ds) <= 8)
stats = {}
for r, c, ds in patterns:
    H = chow(c, ds)[1]
    G = gamma(H)
    D = discriminant(G)
    P = [p.shift(2) for p in G+[D]]
    mins = [min(p.all_coeffs()) for p in P]
    ok = all(v >= 0 and p.eval(0) > 0 for v, p in zip(mins, P))
    print("profile", (c, ds), "rank", r, "deg_q D", D.degree(),
          "min shifted coeffs [gamma...,D]", tuple(mins), "certified", ok)
    if not ok:
        print("D(q) factors", s.factor_list(D.as_expr()), "G(2)", at2(G), "D(2)", D.eval(2))
    stats.setdefault(r, []).append((int(D.eval(2)), c, ds, at2(G), at2(H)))
    if (c, ds) == (2, (1, 2)):
        print("symbolic sample gamma", [s.factor(p.as_expr()) for p in G])
        print("symbolic sample D", s.factor(D.as_expr()))
for r, rows in stats.items():
    print("rank", r, "profiles", len(rows), "minimum D(2), dimensions, gamma(2), H at q=2:", min(rows))
for ds in [(1, 2), (1, 1, 1)]:
    binary_direct(2, ds)
```
