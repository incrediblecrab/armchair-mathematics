```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from fractions import Fraction
from collections import Counter

def search(k, m=2):
    n = k*m
    grid = list(product(range(m+1), repeat=k))
    index = {r: a for a, r in enumerate(grid)}
    monomials = [(i,) for i in range(k)] + list(combinations_with_replacement(range(k), 2))
    features = [[prod(r[i] for i in mon) for mon in monomials] for r in grid]
    edges = []
    for a, r in enumerate(grid):
        multiplicity = prod(comb(m, s) for s in r)
        for j in range(k):
            if r[j] < m:
                s = list(r)
                s[j] += 1
                edges.append((a, index[tuple(s)], (m-r[j])*multiplicity))
    assert sum(w for _, _, w in edges) == n*2**(n-1)

    best = -1
    hist = Counter()
    for c in product((-1, 0, 1), repeat=len(monomials)):
        v = [sum(x*y for x, y in zip(row, c)) for row in features]
        # At threshold h+1, all vertices with value h leave the positive side together.
        delta = dict.fromkeys(v, 0)
        for a, b, w in edges:
            lo, hi = sorted((v[a], v[b]))
            if lo != hi:
                delta[lo] += w
                delta[hi] -= w
        cut = peak = 0
        threshold = min(v)
        for h in sorted(delta):
            cut += delta[h]
            if cut > peak:
                peak, threshold = cut, h+1
        assert cut == 0
        hist[peak] += 1
        key = (sum(x != 0 for x in c), c, threshold)
        if peak > best or (peak == best and key < bestkey):
            best, bestkey = peak, key

    _, c, t = bestkey
    labels = []
    for x in range(2**n):
        r = tuple(((x >> (j*m)) & ((1 << m)-1)).bit_count() for j in range(k))
        labels.append(sum(z*y for z, y in zip(features[index[r]], c)) >= t)
    directed = sum(labels[x] != labels[x ^ (1 << i)] for x in range(2**n) for i in range(n))
    assert directed == 2*best
    symmetric = n*sum(sorted((comb(n-1, r) for r in range(n)), reverse=True)[:2])
    print(dict(k=k, monomials=monomials, polynomials=sum(hist.values()),
               maximizing_polynomials=hist[best], coefficients=c, threshold=t,
               undirected_cut=best, directed_cut=directed, I=str(Fraction(directed, 2**n)),
               ratio=f"{Fraction(best, 2**n)}/sqrt({n})", symmetric_cut=symmetric))

for k in (2, 3):
    search(k)
```
