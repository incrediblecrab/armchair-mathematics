```python
from itertools import combinations, permutations
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

x = sp.Symbol("x")
perms = list(permutations(range(3)))
base = list(combinations((0, 1, 2, 3), 2)) + list(combinations((0, 4, 5, 6), 2))

def brace_orbits(b):
    pending = set(combinations(range(9), b))
    while pending:
        rep = min(pending)
        orbit = set()
        for p in perms:
            for q in perms:
                cells = [(p[i // 3], q[i % 3]) for i in rep]
                orbit.add(tuple(sorted(3*a+c for a, c in cells)))
                orbit.add(tuple(sorted(3*c+a for a, c in cells)))
        assert orbit <= pending
        pending -= orbit
        yield rep, len(orbit)

def rank_and_flats(edges):
    n = len(edges)
    masks = np.arange(1 << n, dtype=np.int32)
    size = np.fromiter((i.bit_count() for i in range(1 << n)), dtype=np.int16)
    independent = np.ones(1 << n, dtype=bool)
    for X in range(1 << 7):
        if X.bit_count() < 2:
            continue
        cap = 2*X.bit_count() - 3
        induced = sum(1 << i for i, (a, b) in enumerate(edges)
                      if X & (1 << a) and X & (1 << b))
        if induced.bit_count() > cap:
            independent &= size[masks & induced] <= cap

    # Maximum independent-subset size over every Boolean lower interval.
    rank = np.where(independent, size, 0)
    for i in range(n):
        h = 1 << i
        v = rank.reshape(-1, 2*h)
        np.maximum(v[:, h:], v[:, :h], out=v[:, h:])
    assert rank[-1] == 11
    dual = size + rank[::-1] - 11
    r = int(dual[-1])

    cyclic = np.ones(1 << n, dtype=bool)
    for i in range(n):
        h = 1 << i
        v = rank.reshape(-1, 2*h)
        cyclic.reshape(-1, 2*h)[:, h:] &= v[:, h:] == v[:, :h]
    flat = cyclic[::-1]
    levels = [np.flatnonzero(flat & (dual == j)).tolist() for j in range(r+1)]
    assert levels[0] == [0] and levels[-1] == [(1 << n)-1]
    parities = size[dual == r] % 2
    signed_mu = (-1)**r * (len(parities) - 2*int(parities.sum()))
    return levels, signed_mu

def chow(levels, signed_mu):
    r = len(levels)-1
    info = {}
    for k in range(1, r+1):
        for F in levels[k]:
            alpha = [0] * (1 << (k-1))
            alpha[0] = 1
            at1, at2 = [1]+[0]*(k-1), [1]+[0]*(k-1)
            L = (F-1) & F
            while L:
                lower = info.get(L)
                if lower is not None:
                    j, flags, f1, f2 = lower
                    offset = 1 << (j-1)
                    for s, val in enumerate(flags):
                        alpha[offset+s] += val
                    at1[j] += f1
                    at2[j] += f2
                L = (L-1) & F

            # Independent evaluation using the augmented recursion, Prop. 4.6.
            f1 = -sum((-1)**(k-j)*(k-j+1)*a for j, a in enumerate(at1))
            f2 = -sum((-1)**(k-j)*((1 << (k-j+1))-1)*a for j, a in enumerate(at2))
            info[F] = k, alpha, f1, f2
    full = (1 << (r-1))-1
    beta = alpha.copy()
    for i in range(r-1):
        for s in range(full+1):
            if s & (1 << i):
                beta[s] -= beta[s ^ (1 << i)]
    assert min(beta) >= 0
    g = [0, 0, 0]
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    assert g[0] == signed_mu > 0
    H = [0]*r
    for i, a in enumerate(g):
        for j in range(r-2*i):
            H[i+j] += a*comb(r-1-2*i, j)
    # Prop. 4.7; with the constant term these two evaluations determine G.
    assert sum(H) == f1 + sum((-1)**(r-j)*a for j, a in enumerate(at1))
    assert sum(v*2**i for i, v in enumerate(H)) == f2 + sum((-2)**(r-j)*a for j, a in enumerate(at2))
    return g, H

rows = []
for b in (4, 5):
    reps = list(brace_orbits(b))
    assert sum(mult for _, mult in reps) == comb(9, b)
    for rep, mult in reps:
        edges = base + [(1+i//3, 4+i%3) for i in rep]
        levels, signed_mu = rank_and_flats(edges)
        g, H = chow(levels, signed_mu)
        a, c, e = g
        D = c*c - 4*a*e
        ratio = Fraction(c*c, 4*a*e) if e else None
        P = sp.Poly.from_list(H[::-1], gens=x)
        roots = (P.sqf_part().degree(), P.count_roots(-sp.oo, 0), P.count_roots(0, sp.oo))
        board = "/".join("".join("1" if 3*i+j in rep else "0" for j in range(3)) for i in range(3))
        print("braces", b, "board", board, "multiplicity", mult, "flat levels", list(map(len, levels)),
              "G", g, "D", D, "ratio", ratio, "H ascending", H, "sqf/negative/positive", roots, flush=True)
        rows.append((b, board, g, ratio))
for b in (4, 5, None):
    subset = [z for z in rows if b is None or z[0] == b]
    finite = [z for z in subset if z[3] is not None]
    if finite:
        best = min(z[3] for z in finite)
        print("minimum", b, best, "boards", [z[1] for z in finite if z[3] == best])
    for cut in map(Fraction, ("-1/2", "-1/4", "-1", "-1/8", "-2", "-3/4", "-1/3")):
        worst = max(a+c*cut+e*cut**2 for _, _, (a,c,e), _ in subset)
        if worst < 0:
            print("common separator", b, cut, "maximum G(cut)", worst)
            break
```
