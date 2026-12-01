```python
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as sp

t = sp.Symbol("t")

def model(n, s):
    r = n - 3
    def primal(i, j):
        return min(3, min(i, 2) + j)

    flats = {}
    for a in range(s + 1):
        for b in range(n - s + 1):
            i, j = s - a, n - s - b
            p = primal(i, j)
            if (i and primal(i - 1, j) != p) or (j and primal(i, j - 1) != p):
                continue
            rho = a + b - 3 + p
            f = [0] * (rho + 1)
            if (a, b) == (0, 0):
                f = [1]
            else:
                for (u, v), (k, h) in flats.items():
                    if u > a or v > b:
                        continue
                    d = rho - k
                    assert d > 0
                    w = -((-1) ** d) * comb(a, u) * comb(b, v)
                    for e, c in enumerate(h):
                        for z in range(e, e + d + 1):
                            f[z] += w * c
            flats[a, b] = rho, f

    H, xH = [0] * (r + 1), [0] * (r + 1)
    for (u, v), (k, f) in flats.items():
        d = r - k
        w = (-1) ** d * comb(s, u) * comb(n - s, v)
        for e, c in enumerate(f):
            H[e + d] += w * c
            xH[e] += w * c
    assert H[-1] == 0 and xH == [0] + H[:-1]
    H.pop()
    assert H == H[::-1]
    rem, g = H[:], []
    for i in range((r - 1) // 2 + 1):
        c = rem[i]
        g.append(c)
        for j in range(r - 2*i):
            rem[i+j] -= c * comb(r - 1 - 2*i, j)
    assert not any(rem)
    assert g[0] == comb(n - 1, 3) - comb(s, 3)
    return tuple(g), tuple(H)

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    Q = P.sqf_part()
    seq = Q.sturm()
    left = variations(p.LC() * (-1)**p.degree() for p in seq)
    right = variations(p.TC() for p in seq)
    return P.degree(), Q.degree(), left, right

def histograms(sizes, budget, prefix=()):
    if not sizes:
        if any(prefix[1:]):
            yield prefix
        return
    cost = comb(sizes[0], 2)
    for m in range(budget // cost + 1):
        yield from histograms(sizes[1:], budget - cost*m, prefix + (m,))

def homogeneous(g, p, q):
    d = len(g) - 1
    return sum(c * (-p)**j * q**(d-j) for j, c in enumerate(g))

def simplex_certificate(base, deltas, costs, budget):
    # Positive multiples of G at every vertex of the fractional pair-budget simplex.
    vertices = [base] + [
        tuple(cost*b + budget*z for b, z in zip(base, delta))
        for cost, delta in zip(costs, deltas)
    ]
    if any(v[0] <= 0 or v[-1] <= 0 for v in vertices):
        return None
    d = len(base) - 1
    for height in (4, 8, 16, 32, 64, 128, 256, 512):
        grid = sorted({Fraction(p, q) for p in range(1, min(16, height)+1)
                       for q in range(1, height+1)})
        cuts = []
        for f in grid:
            sign = (-1)**(len(cuts) + 1)
            if all(sign * homogeneous(v, f.numerator, f.denominator) > 0 for v in vertices):
                cuts.append(-f)
                if len(cuts) == d - 1:
                    return [str(c) for c in cuts]
    return None

for n in range(8, 15):
    sizes = tuple(range(3, n - 2))
    budget = comb(n, 2)
    base, _ = model(n, 0)
    single = [model(n, s) for s in sizes]
    deltas = [tuple(a-b for a, b in zip(g, base)) for g, _ in single]
    counts, bad = Counter(), []
    d = (n - 4) // 2
    for m in histograms(sizes, budget):
        g = tuple(b + sum(k*z for k, z in zip(m, row))
                  for b, row in zip(base, zip(*deltas)))
        assert g[0] > 0
        deg, qdeg, L, R = sturm(g)
        counts[deg, qdeg, L, R] += 1
        if L - R != qdeg:
            lines = sorted((s for s, k in zip(sizes, m) for _ in range(k)), reverse=True)
            impossible = any(sum(lines[:j]) - comb(j, 2) > n for j in range(1, len(lines)+1))
            bad.append((m, g, qdeg, L, R, impossible))
    cert = simplex_certificate(base, deltas, [comb(s, 2) for s in sizes], budget)
    print("n", n, "profiles", sum(counts.values()), "(deg,degQ,V-,V0):", dict(counts),
          "failures", len(bad), "not ruled out by union bound", sum(not x[-1] for x in bad),
          "fractional-simplex cuts from 0 toward -infinity", cert, flush=True)
    if bad:
        print("first failures, potentially feasible first:", sorted(bad, key=lambda x:x[-1])[:6])
    if n in (8, 14):
        print("single largest line:", sizes[-1], "G,H* ascending:", single[-1], flush=True)
```
