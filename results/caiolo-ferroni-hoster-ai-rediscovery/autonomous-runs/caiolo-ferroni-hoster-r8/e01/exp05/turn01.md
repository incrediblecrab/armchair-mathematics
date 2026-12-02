```python
from itertools import product
from functools import cache
from math import comb, prod, factorial, gcd
from fractions import Fraction
import numpy as np
import sympy as sp

def build(r):
    k, ordinary, exceptional = (3, 5, 6) if r == 7 else (4, 6, 8)
    g = [0 if not j else k if j.bit_count() == 1 else
         exceptional if j == 12 else ordinary if j.bit_count() == 2 else r
         for j in range(16)]
    assert all(g[i] + g[j] >= g[i | j] + g[i & j]
               and (i & j != i or g[i] <= g[j])
               for i in range(16) for j in range(16))

    @cache
    def rank(t):
        return min(g[j] + sum(t[i] for i in range(4) if not (j >> i & 1))
                   for j in range(16))

    types = sorted((t for t in product(range(k + 1), repeat=4)
                    if all(v == k or rank(t[:i] + (v+1,) + t[i+1:]) > rank(t)
                           for i, v in enumerate(t))), key=rank)
    idx = {t: i for i, t in enumerate(types)}
    edges = []
    for t in types:
        row = []
        for s in product(*(range(v+1) for v in t)):
            if s == t or s not in idx:
                continue
            fixed = prod(comb(v, u) for u, v in zip(s, t) if v < k)
            variable = tuple((i, u) for i, (u, v) in enumerate(zip(s, t))
                             if v == k and 0 < u < k)
            row.append((idx[s], rank(t)-rank(s), fixed, variable))
        edges.append(row)
    assert types[0] == (0,)*4 and types[-1] == (k,)*4

    def solve(sizes):
        # F B = identity; H = F D. B_d=(-1)^d [d+1]_x, D_d=(-x)^d.
        F = [[1]]
        choices = {(i, j): comb(n, j) for i, n in enumerate(sizes)
                   for j in range(1, k)}
        for t, row in zip(types[1:], edges[1:]):
            h = rank(t)
            mass = [[0]*(h-d+1) for d in range(h+1)]
            for s, d, fixed, variable in row:
                w = fixed
                for a in variable:
                    w *= choices[a]
                z = mass[d]
                for j, v in enumerate(F[s]):
                    z[j] += w*v
            f = [0]*(h+1)
            for d in range(1, h+1):
                sign = 1 if d % 2 else -1
                for j, v in enumerate(mass[d]):
                    for b in range(j, j+d+1):
                        f[b] += sign*v
            F.append(f)
        H = F[-1].copy()
        for d in range(1, r+1):
            for j, v in enumerate(mass[d]):
                H[j+d] += (-1)**d*v
        assert H.pop() == 0 and H == H[::-1]
        gamma = []
        for i in range(4):
            gamma.append(H[i] - sum(gamma[j]*comb(r-1-2*j, i-j)
                                    for j in range(i)))
        assert all(H[i] == sum(a*comb(r-1-2*j, i-j) for j, a in enumerate(gamma)
                               if 0 <= i-j <= r-1-2*j) for i in range(r))
        return tuple(gamma)

    return solve, len(types), sum(map(len, edges))

def disc(v):
    a,b,c,d = v
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def mul(p, q):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            n = i+j
            out[n] = out.get(n, 0) + a*b
    return {i:a for i,a in out.items() if a}

def lin(terms):
    out = {}
    for w, p in terms:
        for i, a in p.items():
            out[i] = out.get(i, 0) + w*a
    return {i:a for i,a in out.items() if a}

def experiment(r):
    k = r-4
    dim = 4 if r == 7 else 2
    sizes = (lambda u: tuple(k+i for i in u)) if r == 7 else (
            lambda u: (k+u[0], k, k+u[1], k))
    solve, nt, ne = build(r)
    grid = list(product(range(k), repeat=dim))
    values = np.empty((k,)*dim + (4,), dtype=object)
    for u in grid:
        values[u] = solve(sizes(u))
    base = tuple(values[(0,)*dim])
    print("rank", r, "types", nt, "strict type incidences", ne,
          "grid", len(grid), "base R descending", base, "base disc", disc(base))
    print("grid discriminant range", min(disc(values[u]) for u in grid),
          max(disc(values[u]) for u in grid))

    # Integer monomial coefficients in the shifts n_i-k; common scale S.
    # Per-variable degree <= k-1: a descending chain leaves 'whole' only once.
    S = factorial(k-1)**dim
    L = factorial(k-1)*sp.Matrix([[j**i for i in range(k)] for j in range(k)]).inv()
    L = np.array([[int(L[i,j]) for j in range(k)] for i in range(k)], dtype=object)
    coeff = values.copy()
    for ax in range(dim):
        coeff = np.moveaxis(np.tensordot(L, np.moveaxis(coeff, ax, 0),
                                         axes=(1,0)), 0, ax)
    radix = 4*(k-1)+1
    key = lambda u: sum(i*radix**j for j,i in enumerate(u))
    P = [{key(u): int(coeff[u][j]) for u in grid if coeff[u][j]} for j in range(4)]
    for shift in [tuple(k+1+i for i in range(dim)), (10,)*dim]:
        actual = solve(sizes(shift))
        interp = tuple(sum(int(coeff[u][j])*prod(t**e for t,e in zip(shift,u))
                           for u in grid) for j in range(4))
        assert interp == tuple(S*v for v in actual)
    a,b,c,d = P
    bc,ad,b2,c2 = mul(b,c),mul(a,d),mul(b,b),mul(c,c)
    Delta = lin([(1,mul(bc,bc)), (-4,mul(mul(a,c),c2)), (-4,mul(b2,mul(b,d))),
                 (-27,mul(ad,ad)), (18,mul(ad,bc))])
    assert Delta[0] == S**4*disc(base)
    print("Delta scale", S**4, "nonzero coefficients", len(Delta),
          "negative", sum(v<0 for v in Delta.values()), "min", min(Delta.values()),
          "constant", Delta[0])
    # Look for simpler certificates: two common negative root separators
    # whose evaluations have a fixed coefficient-wise sign on the whole orthant.
    for sign in [1,-1]:
        hits = []
        for t in sorted({Fraction(i,j) for j in [1,2,4,8] for i in range(1,129)}):
            n,e = t.numerator,t.denominator
            E = lin([((-n)**(3-i)*e**i, p) for i,p in enumerate(P)])
            if sign*E.get(0,0)>0 and all(sign*v>0 for v in E.values()):
                hits.append(t)
        if hits:
            print("R(-t) sign", sign, "certified sampled t range", str(hits[0]),
                  str(hits[-1]), "integer examples", [int(t) for t in hits if t.denominator==1][:12])
    if any(v < 0 for v in Delta.values()):
        print("negative coefficient examples", [(i,v) for i,v in Delta.items() if v<0][:3])
    return P, Delta

results = {r:experiment(r) for r in (7,8)}
```
