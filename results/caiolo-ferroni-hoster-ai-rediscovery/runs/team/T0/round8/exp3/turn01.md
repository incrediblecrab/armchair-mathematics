```python
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp

t = sp.symbols("t")
masks = np.arange(1024)
sizes = np.array([s.bit_count() for s in range(1024)])
edges = [(a, b) for a in range(3) for b in range(3, 7)]

def graphic_ranks(second):
    marked = [(0, 3), second]
    ordinary = [e for e in edges if e not in marked]
    ranks = np.empty((2, 2, 1024), dtype=np.int64)
    for a in range(2):
        for b in range(2):
            for s in range(1024):
                components = list(range(7))
                es = [e for k, e in enumerate(ordinary) if s >> k & 1]
                for u, v in es + marked[:a] + marked[1:1+b]:
                    x, y = components[u], components[v]
                    if x != y:
                        components = [x if z == y else z for z in components]
                ranks[a, b, s] = 7 - len(set(components))
    return ranks

def gamma(m, q):
    I, J = [0, 1, 2, 3, m], [0, 1, 2, 3, 2*m]
    def rank(i, j):
        return np.minimum(sizes + i + j, q[int(i > 0), int(j > 0)] + 3)

    flat_rank = np.full((5, 5, 1024), -1, dtype=np.int64)
    for a, i in enumerate(I):
        for b, j in enumerate(J):
            r = rank(i, j)
            flat = np.ones(1024, dtype=bool)
            for k in range(10):
                bit = 1 << k
                flat &= ((masks & bit) != 0) | (r[masks | bit] > r)
            if i < m:
                flat &= rank(i+1, j) > r
            if j < 2*m:
                flat &= rank(i, j+1) > r
            flat_rank[a, b, flat] = r[flat]

    B = [np.array([[comb(n, k) for k in K] for n in K], dtype=np.int64)
         for K in (I, J)]
    def contained(v):
        # Sum over the ordinary submasks and all labeled bundle subchoices.
        for k in range(10):
            w = v.reshape(5, 5, -1, 2, 1 << k)
            w[:, :, :, 1, :] += w[:, :, :, 0, :]
        v = np.einsum("ai,ijk->ajk", B[0], v)
        return np.einsum("bj,ajk->abk", B[1], v)

    # Every partial flag extends to a maximal flag, of which there are at
    # most n^9 (one ordered basis suffices to specify a maximal flag).
    assert (10 + 3*m)**9 < 2**63
    f = [0]*256
    def flags(S, lo, v):
        f[S] = int(v[-1, -1, -1])
        for r in range(lo, 9):
            flags(S | (1 << (r-1)), r+1, contained(v * (flat_rank == r)))
    flags(0, 1, np.ones_like(flat_rank))
    assert f[1] == 10 + 3*m and f[2] == comb(10 + 3*m, 2)

    h = f.copy()
    for k in range(8):
        for S in range(256):
            if S >> k & 1:
                h[S] -= h[S ^ (1 << k)]
    assert min(h) >= 0
    G = [0]*5
    for S in range(128):
        if not (S & (S << 1)):
            G[S.bit_count()] += h[255 ^ S]

    # Independent constant-coefficient check: characteristic polynomial at 0,
    # counting spanning subsets, including partial saturated nonflats.
    mu = 0
    for i in range(m+1):
        for j in range(2*m+1):
            p = sizes[rank(i, j) == 9]
            mu += ((-1)**(i+j) * comb(m, i) * comb(2*m, j)
                   * int(np.sum(1 - 2*(p % 2))))
    assert G[0] == -mu
    return G

for name, second in [("adjacent", (0, 4)), ("disjoint", (1, 4))]:
    q = graphic_ranks(second)
    rows = [gamma(m, q) for m in range(4, 10)]
    print(name, "m=4..9 gamma vectors:", rows, flush=True)
    D = []
    while rows:
        D.append(rows[0])
        rows = [[b-a for a, b in zip(x, y)] for x, y in zip(rows, rows[1:])]
    assert D.pop() == [0]*5
    print(name, "Newton rows, basis binom(m-4,k):", D, flush=True)
    for title, row in [("m=4", D[0]), ("leading in m", D[-1])]:
        p = sp.Poly(sum(c*t**k for k, c in enumerate(row)), t)
        print(title, "Sturm negative roots", p.count_roots(-sp.oo, 0),
              "isolators", p.intervals(eps=sp.Rational(1, 100000)), flush=True)
    cuts = [Fraction(-2)**0 * (-Fraction(2)**e) for e in range(-14, 8)]
    for sign in (-1, 1):
        good = [str(s) for s in cuts if all(
            sign*sum(c*s**k for k, c in enumerate(row)) > 0 for row in D)]
        print(name, "common strict sign", sign, "at", good, flush=True)
```
