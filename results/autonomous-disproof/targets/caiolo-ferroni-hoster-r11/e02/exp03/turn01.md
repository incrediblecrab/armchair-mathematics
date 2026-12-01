```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

A, B = (0, 1, 2), (3, 4, 5, 6)
cross = tuple((u, v) for u in A for v in B if (u, v) != (0, 3))
chords = tuple(combinations(A, 2)) + tuple(combinations(B, 2))
group = [(0, *a, 3, *b) for a in permutations(A[1:]) for b in permutations(B[1:])]
y = sp.Symbol("y")

def orbit(C):
    return {tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in C)) for p in group}

def compute(edges):
    m = len(edges)
    n, r = 1 << m, m - 6
    parts = [tuple(range(7))]
    for u, v in edges:
        merge = {p: tuple(p[u] if a == p[v] else a for a in p) for p in set(parts)}
        parts += [merge[p] for p in parts]
    nc = {p: len(set(p)) for p in set(parts)}
    c = np.fromiter((nc[p] for p in parts), dtype=np.int16, count=n)
    size = np.fromiter((i.bit_count() for i in range(n)), dtype=np.int16, count=n)
    q = size - 7 + c  # corank of the complementary flat
    cyclic = np.ones(n, dtype=bool)
    for i in range(m):
        cc = c.reshape(-1, 2, 1 << i)
        cyclic.reshape(-1, 2, 1 << i)[:, 1] &= cc[:, 1] == cc[:, 0]
    levels = [np.flatnonzero(cyclic & (q == j)) for j in range(r + 1)]
    assert levels[0].tolist() == [0] and levels[r].tolist() == [n - 1]

    # h[B] is the top-column entry at the flat E\B. The empty
    # submask contributes (-x)^j - (-1)^j(1+...+x^j) at corank j.
    h = np.zeros((n, r), dtype=object)
    h[0, 0] = 1
    for j in range(1, r + 1):
        h[levels[j], :j] = (-1)**(j + 1)
    for j in range(1, r):
        z = np.zeros((n, j), dtype=object)
        z[levels[j]] = h[levels[j], :j]
        for i in range(m):
            v = z.reshape(-1, 2, 1 << i, j)
            v[:, 1] += v[:, 0]
        for t in range(j + 1, r + 1):
            d = t - j
            ids = levels[t]
            term = (-1)**(d + 1) * z[ids]
            for shift in range(d + 1):
                h[ids, shift:shift+j] += term

    H = list(map(int, h[-1]))
    assert H == H[::-1]
    # Independent constant term: the flow polynomial at zero is the
    # alternating sum over forests, including the empty forest.
    mu = sum((-1)**(m - int(s)) for s in size[q == 0])
    assert H[0] == (-1)**r * mu
    residual, gamma = H.copy(), []
    for i in range((r - 1)//2 + 1):
        a = residual[i]
        gamma.append(a)
        for k in range(r - 2*i):
            residual[i+k] -= a * comb(r - 1 - 2*i, k)
    assert not any(residual)
    return tuple(gamma), int(cyclic.sum())

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    P = sp.Poly.from_list(g[::-1], y, domain=sp.QQ)
    S = P.sqf_part().sturm()
    left = variations([sp.sign((-1)**f.degree() * f.LC()) for f in S])
    right = variations([sp.sign(f.eval(0)) for f in S])
    return int(P.degree()), int(S[0].degree()), left, right, int(P.discriminant())

def scaled(g, t):
    a, b = t.numerator, t.denominator
    return sum(v * (-a)**i * b**(len(g)-1-i) for i, v in enumerate(g))

for k in (2, 4):
    seen, rows = set(), []
    for C in combinations(chords, k):
        if C in seen:
            continue
        O = orbit(C)
        assert not (seen & O)
        seen.update(O)
        g, nf = compute(cross + C)
        deg, sfdeg, left, right, disc = sturm(g)
        rows.append((C, len(O), g, nf, disc, (deg, sfdeg, left, right)))
        if g[0] <= 0 or left - right != sfdeg:
            print("CANDIDATE", C, "gamma", g, "Sturm", (sfdeg, left, right), flush=True)
    assert len(seen) == sum(row[1] for row in rows) == comb(9, k)
    print("rank", 5+k, "labeled", len(seen), "orbits", len(rows),
          "distinct gamma", len({z[2] for z in rows}), flush=True)
    counts = Counter()
    for C, w, g, nf, disc, signature in rows:
        counts[signature] += w
    print("labeled counts by (degree,squarefree degree,V(-inf),V(0))", dict(counts))
    print("flat count range", min(z[3] for z in rows), max(z[3] for z in rows))
    print("minimum discriminant row (chords,orbit size,gamma,flats,disc,Sturm):",
          min(rows, key=lambda z: z[4]))
    print("maximum discriminant:", max(z[4] for z in rows))
    print("uniform sign certificates: t, min and max of denominator(t)^degree * Gamma(-t)")
    for t in map(Fraction, ("0","1/128","1/64","1/32","1/16","1/8","1/4","1/2","1","2","4","8","16")):
        vals = [scaled(z[2], t) for z in rows]
        if min(vals) > 0 or max(vals) < 0:
            print(str(t), min(vals), max(vals))
    print("leading gamma range", min(z[2][-1] for z in rows), max(z[2][-1] for z in rows), flush=True)
```
