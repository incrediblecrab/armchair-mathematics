```python
from itertools import combinations, combinations_with_replacement
from math import comb, prod
from fractions import Fraction
import numpy as np
import sympy as sp

triples = sorted(
    (v for v in combinations_with_replacement(range(1, 8), 3) if 6 <= sum(v) <= 9),
    key=lambda v: (sum(v), v),
)
sizes = {v: (1,) * 6 + v for v in triples}
shape = tuple(1 + max(m[i] for m in sizes.values()) for i in range(9))
R = max(sum(m) - 3 for m in sizes.values())
t = sp.symbols("t")

def line(s):
    return sum(1 << (int(c) - 1) for c in s)

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    G = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    S = G.sqf_part()
    seq = S.sturm()
    inf = [sp.sign(p.LC()) for p in seq]
    return (S.degree(),
            variations([s * (-1)**p.degree() for s, p in zip(inf, seq)]),
            variations([sp.sign(p.nth(0)) for p in seq]),
            variations(inf))

def compute(pappus):
    lines = {line(s) for s in "123 456 157 247 168 348 269 359".split()}
    if pappus:
        lines.add(line("789"))
    rank = [2 if s in lines else min(3, s.bit_count()) for s in range(512)]

    # Corank of the dual flat with complement y; -1 discards nonflats.
    corank = np.full(shape, -1, dtype=int)
    for y in np.ndindex(shape):
        if sum(y[6:]) > 9:
            continue
        s = sum(1 << i for i, n in enumerate(y) if n)
        if all(n != 1 or rank[s ^ (1 << i)] == rank[s] for i, n in enumerate(y)):
            corank[y] = sum(y) - rank[s]

    rows = [np.flatnonzero(corank.ravel() == k) for k in range(R + 1)]
    index = {v: np.ravel_multi_index(m, shape) for v, m in sizes.items()}
    P = np.zeros((corank.size, R + 1), dtype=object)
    for h, I in enumerate(rows):
        P[I, h] = (-1)**h

    for k in range(R):
        # Z[y] = sum_{z<=y, corank(z)=k} prod_i binom(y_i,z_i) P[z].
        Z = np.zeros_like(P)
        Z[rows[k]] = P[rows[k]]
        tensor = Z.reshape(shape + (R + 1,))
        for axis, n in enumerate(shape):
            B = tensor.swapaxes(0, axis)
            for j in range(n - 1, 0, -1):
                for i in range(j):
                    B[j] += comb(j, i) * B[i]

        if k == 1:
            assert all(p == 1 for p in P[rows[1], 0])
            hyperplanes = {v: int(Z[idx, 0]) for v, idx in index.items()}

        for h in range(k + 1, R + 1):
            I = rows[h]
            d = h - k
            term = (-1)**d * Z[I, :k + 1]
            block = P[I]
            for j in range(d + 1):
                block[:, j:j + k + 1] -= term
            P[I] = block

    results = {}
    for v, m in sizes.items():
        r = sum(m) - 3
        assert corank[m] == r
        coeff = list(map(int, P[index[v]]))
        assert not any(coeff[r:]) and coeff[:r] == coeff[:r][::-1]
        rem = coeff[:r]
        g = []
        for j in range((r - 1)//2 + 1):
            a = rem[j]
            g.append(a)
            for i in range(r - 2*j):
                rem[i + j] -= a * comb(r - 1 - 2*j, i)
        assert not any(rem)

        # Independent input checks: primal circuit count and T_N(0,1).
        hp = sum(comb(n, 2) for n in m)
        mu_abs = 0
        for k in range(5):
            for J in combinations(range(9), k):
                s = sum(1 << i for i in J)
                w = prod(m[i] for i in J)
                if rank[s] == k:
                    mu_abs += (-1)**(3 - k) * w
                elif all(rank[s ^ (1 << i)] == k - 1 for i in J):
                    hp += w
        assert hp == hyperplanes[v] and mu_abs == g[0]
        results[v] = (hp, g, sturm(g))
    return results

N, P = compute(False), compute(True)
print("Each entry: (dual hyperplanes, gamma ascending, (deg square-free, V(-inf), V(0), V(+inf)))")
hits = []
for v in triples:
    assert N[v][0] - P[v][0] == 5 * prod(v)
    assert N[v][1][0] - P[v][1][0] == prod(v)
    print(v, "non-Pappus", N[v], "Pappus", P[v])
    for name, result in (("non-Pappus", N[v]), ("Pappus", P[v])):
        _, g, (d, vm, vz, vp) = result
        if vm - vz != d or g[0] == 0:
            hits.append((name, v, result))
print("Candidates:", hits)
print("Every Pappus gamma coefficient strictly smaller:",
      all(all(a > b for a, b in zip(N[v][1], P[v][1])) for v in triples))

def sign_at(g, u):
    n, q = u.numerator, u.denominator
    d = len(g) - 1
    val = sum(a * n**j * q**(d-j) for j, a in enumerate(g))
    return (val > 0) - (val < 0)

# Look for a single list of rational root separators for both twins at each rank.
grid = sorted({Fraction(j, 8) * Fraction(2)**e for e in range(-18, 12)
               for j in range(8, 16)})
for r in range(9, 13):
    gs = [family[v][1] for v in triples if sum(v) + 3 == r for family in (N, P)]
    d = len(gs[0]) - 1
    assert all(len(g) == d + 1 and g[-1] > 0 and g[0] > 0 for g in gs)
    separators = [Fraction(0)]
    for u in grid:
        if len(separators) == d:
            break
        if all(sign_at(g, -u) == (-1)**len(separators) for g in gs):
            separators.append(-u)
    print("rank", r, "polynomials", len(gs), "degree", d,
          "common alternating sign points from 0:",
          [str(q) for q in separators] + (["-inf"] if len(separators) == d else []))
```
