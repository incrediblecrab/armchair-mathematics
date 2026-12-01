```python
from math import comb, prod
from collections import Counter
import sympy as sp

z = sp.Symbol("c")

def subset_prefixes(n):
    # P[h][k][s] counts k-subsets of {0,...,h-1} with sum s mod n.
    row = [[int(k == 0 and s == 0) for s in range(n)] for k in range(8)]
    P = [row]
    for i in range(n):
        row = [row[0]] + [
            [row[k][s] + row[k-1][(s-i) % n] for s in range(n)]
            for k in range(1, 8)
        ]
        P.append(row)
    return P

def gamma(n, h, c):
    m6 = comb(n, 6) - comb(h, 6) - 7*c
    assert m6 >= 0
    f = []
    for mask in range(64):
        ranks = [i+1 for i in range(5) if mask & (1 << i)]
        j = ranks[-1] if ranks else 0
        chains = prod(comb(b, a) for a, b in zip(ranks, ranks[1:]))
        largest = (comb(h, j) + c*comb(7, j) + m6*comb(6, j)
                   if mask & 32 else comb(n, j))
        f.append(chains * largest)
    beta = f[:]
    for i in range(6):
        bit = 1 << i
        for mask in range(64):
            if bit & mask:
                beta[mask] -= beta[mask ^ bit]
    g = [0]*4
    for S in range(32):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[63 ^ S]
    assert g[0] == comb(n-1, 6) - comb(h-1, 6) - c
    return tuple(g)

def disc(g):
    d, b, a, l = g  # d + b*t + a*t^2 + l*t^3
    return a*a*b*b - 4*l*b**3 - 4*a**3*d - 27*l*l*d*d + 18*l*a*b*d

def sign_tests(g):
    d, b, a, l = g
    return (l, d-b+a-l, -1000*d+100*b-10*a+l, d)

pairs = triples = positive = 0
locations = Counter()
critical_counts = Counter()
slopes = set()
best = biggest = margins = None
for n in range(10, 33):
    P = subset_prefixes(n)
    for h in range(8, n-1):
        hist = [P[n][7][s] - P[h][7][s]
                - sum(P[h][6][(s-i) % n] for i in range(h, n))
                for s in range(n)]
        assert min(hist) >= 0
        assert sum(hist) == comb(n, 7) - comb(h, 7) - (n-h)*comb(h, 6)
        C = max(hist)
        residue = hist.index(C)
        biggest = max(biggest or (0,), (C, n, h, residue))
        g0, g1 = gamma(n, h, 0), gamma(n, h, 1)
        slope = tuple(b-a for a, b in zip(g0, g1))
        slopes.add(slope)
        def at(k):
            return tuple(a+k*b for a, b in zip(g0, slope))
        assert at(C) == gamma(n, h, C)
        for k in (0, C):
            vals = sign_tests(at(k))
            margins = vals if margins is None else tuple(map(min, margins, vals))
        D = disc([sp.Poly.from_list([b, a], z, domain=sp.ZZ)
                  for a, b in zip(g0, slope)])
        derivative = D.diff()
        boxes = (derivative.intervals(inf=0, sup=C, eps=sp.Rational(1, 4))
                 if derivative.degree() > 0 else [])
        critical_counts[len(boxes)] += 1
        candidates = {0, C}
        for (lo, hi), mult in boxes:
            candidates.update(range(max(0, int(sp.floor(lo))),
                                    min(C, int(sp.ceiling(hi))) + 1))
        value, k = min((disc(at(k)), k) for k in candidates)
        assert value == D.eval(k)
        locations["c=C" if k == C else "c=0" if k == 0 else "interior"] += 1
        pairs += 1
        triples += C+1
        positive += value > 0
        record = (value, n, h, k, C, residue)
        if best is None or record < best:
            best = record
            detail = (g0, slope, at(k), tuple(reversed(D.all_coeffs())))

print("pairs, parameter triples, strictly positive pair minima:", pairs, triples, positive)
print("minimizer locations:", dict(locations), "critical-point counts:", dict(critical_counts))
print("global minimum (disc,N,h,c,C,residue):", best)
print("at that pair (gamma at 0, slope, minimizing gamma, quartic constant-first):", detail)
print("all distinct gamma slopes:", sorted(slopes))
print("minima of (leading gamma, Gamma(-1), -1000 Gamma(-1/10), Gamma(0)):", margins)
print("largest residue class (C,N,h,residue):", biggest)
```
