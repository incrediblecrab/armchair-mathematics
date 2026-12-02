```python
from pathlib import Path
from functools import cache
from collections import Counter
from fractions import Fraction
from math import comb, prod
import json, sys

work = Path("fourflats-7x7w3ywa").resolve()
sys.path.insert(0, str(work))
import sweep4 as sw

results = {}
for line in (work / "results.jsonl").read_text().splitlines():
    b, g, st = json.loads(line)
    results[tuple(map(tuple, b))] = (tuple(g), tuple(st))
assert set(results) == {tuple(sorted(b)) for m in (5, 6) for b in sw.classes(m)}

def cleared(g, x):
    a, b = x.numerator, x.denominator
    d = len(g)-1
    return sum(c*a**i*b**(d-i) for i, c in enumerate(g))

for m in (5, 6):
    polys = {g for blocks, (g, _) in results.items() if len(sw.direct(blocks)) == m}
    d = m-1
    grid = sorted({Fraction(-a, b) for a in range(1, 65) for b in range(1, 65)})
    # Find the simplest ordered rational separators shared by the whole sweep.
    paths = {(): 0}
    for k in range(1, d):
        sign = (-1)**(d-k)
        new = {}
        for x in grid:
            if not all(sign*cleared(g, x) > 0 for g in polys):
                continue
            eligible = [(cost, path) for path, cost in paths.items() if not path or path[-1] < x]
            if eligible:
                cost, path = min(eligible)
                new[path+(x,)] = cost + abs(x.numerator) + x.denominator
        paths = new
    if paths:
        xs = min(paths, key=lambda p: (paths[p], p))
        minima = [min(g[-1] for g in polys)]
        minima += [min((-1)**(d-k)*cleared(g, x) for g in polys) for k, x in enumerate(xs, 1)]
        minima += [min(g[0] for g in polys)]
        print("m", m, "common interior separators", tuple(map(str, xs)),
              "positive signed minima (leading, cleared interiors, constant)", minima, flush=True)
    else:
        print("m", m, "no common separators on this grid", flush=True)

@cache
def rank(i):
    return sw.lib.dim4(i)

@cache
def column(i):
    # Z[s,i] = number of flats in representative i of restriction type s.
    n = rank(i)
    sums = Counter()
    for j, mult in sw.deck(i).items():
        for s, v in column(j).items():
            sums[s] += mult*v
    for s, v in sums.items():
        sums[s], rem = divmod(v, (1 << (n-rank(s)))-1)
        assert rem == 0
    sums[i] = 1
    return sums

def definition(i):
    # Aggregating an interval matrix over its lower endpoint types preserves
    # convolution. Thus Z is aggregated zeta, and Z_a[s,j]=a^(rj-rs)Z[s,j].
    # The signed reversed characteristic kernel at X is K = Z_{-X}^{-1} Z_{-1}.
    n = rank(i)
    X = 1 << 96
    # Theorem 4.9 and the R-labeling bound each coefficient by 2^(n-1)
    # times the number of ambient complete flags, so radix decoding is exact.
    assert (1 << (n-1))*prod((1 << j)-1 for j in range(1, n+1)) < X
    ids = sorted(column(i), key=rank, reverse=True)
    idx = {s: k for k, s in enumerate(ids)}
    edges = [[(idx[s], rank(j)-rank(s), v) for s, v in column(j).items() if s != j]
             for j in ids]
    assert len([s for s in ids if rank(s) == 0]) == 1
    N = len(ids)
    w = [0]*N
    w[idx[i]] = 1
    h = w[-1]
    for _ in range(n):
        rhs = w.copy()
        for j, val in enumerate(w):
            if val:
                for s, gap, v in edges[j]:
                    rhs[s] += (-1 if gap & 1 else 1)*v*val
        for j, es in enumerate(edges):
            val = rhs[j]
            if val:
                for s, gap, v in es:
                    term = (v*val) << (96*gap)
                    rhs[s] += term if gap & 1 else -term
        # Apply the strictly off-diagonal part of the reduced kernel.
        for j in range(N):
            w[j], rem = divmod(rhs[j]-w[j], X-1)
            assert rem == 0
        h += w[-1]
    assert all(v == 0 for v in w[:-1])
    coeff = []
    for _ in range(n):
        h, a = divmod(h, X)
        coeff.append(a)
    assert h == 0 and coeff == coeff[::-1]
    return tuple(coeff), N

for ks in [(3,), (2,1), (1,1,1)]:
    blocks = tuple(sorted((7,k) for k in ks))
    H, ntypes = definition(sw.root(sw.direct(blocks)))
    assert sw.gamma(H) == results[blocks][0]
    print("m=6 p-blocks", ks, "lower types", ntypes,
          "defining inversion, H ascending through degree 5", H[:6],
          "direct H (degree,square-free degree,V(-inf),V(0))", sw.sturm(H), flush=True)
```
