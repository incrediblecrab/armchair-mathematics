```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial
import numpy as np

def mask(parts):
    return sum(1 << (x - 1) for x in parts if x)

def interval(mu, ceiling):
    # At every x, the number of parts >= x must lie between the two bounds.
    codes = np.array([0], dtype=np.uint32)
    counts = np.array([0], dtype=np.uint8)
    for x in range(ceiling[0], 0, -1):
        lo = sum(p >= x for p in mu)
        hi = sum(p >= x for p in ceiling)
        skip = counts >= lo
        take = (counts + 1 >= lo) & (counts < hi)
        codes = np.concatenate((codes[skip], codes[take] | (1 << (x - 1))))
        counts = np.concatenate((counts[skip], counts[take] + 1))
    codes.sort()
    return codes

@cache
def basis(m, d):
    p = [1]
    for b in range(-d, m-d):
        p = [b*x+y for x, y in zip(p+[0], [0]+p)]
    return p

def run(u):
    v = u + 8
    r = v // 2
    ceiling = tuple(v - 2*i + 1 for i in range(1, r+1))
    mu = tuple(u-1-i if i < u//2 else 0 for i in range(1, r+1))
    def common(i):
        return i >= u//2 and v-i >= u-1

    cases = []
    for q in (2, 3):
        for extra in combinations(range(2, r), q):
            rows = (1, *extra, r)
            if not any(map(common, rows)):
                continue
            lam = tuple(v-min(b for b in rows if b >= i)-i+1 for i in range(1, r+1))
            cases.append((rows, lam, sum(lam)-sum(mu), any(map(common, extra))))

    # A common maximum covers the whole inner diagram, so all these intervals
    # have exactly the same bottom. One zeta sweep evaluates every top at once.
    S = interval(mu, ceiling)
    targets = np.array([mask(lam) for _, lam, _, _ in cases], dtype=np.uint32)
    ix = np.searchsorted(S, targets)
    assert np.array_equal(S[ix], targets)
    layers = []
    higher = np.zeros(len(S), dtype=np.uint8)
    for x in range(ceiling[0], 0, -1):
        bit = 1 << (x-1)
        has = (S & bit) != 0
        removable = has if x == 1 else has & ((S & (bit >> 1)) == 0)
        for i in range(r):
            if mu[i] < x <= ceiling[i]:
                dst = np.flatnonzero(removable & (higher == i)).astype(np.int32)
                source_codes = S[dst] - max(1, bit >> 1)
                src = np.searchsorted(S, source_codes).astype(np.int32)
                assert np.array_equal(S[src], source_codes)
                layers.append((i, x, dst, src))
        higher += has
    layers.sort(key=lambda z: z[:2])
    ways = np.ones(len(S), dtype=object)
    values = [ways[ix].tolist()]
    for k in range(1, max((m-9)//2 for _, _, m, _ in cases)+3):
        for _, _, dst, src in layers:
            ways[dst] += ways[src]
        values.append(ways[ix].tolist())
    print("u, shared interval states, outer shapes:", u, len(S), len(cases), flush=True)

    out = []
    for j, (rows, lam, m, extra_common) in enumerate(cases):
        D = m-9
        half = []
        for k in range(D//2+1):
            half.append(values[k][j] - sum(a*comb(m+k-d, m) for d, a in enumerate(half)))
        A = [half[min(d, D-d)] for d in range(D+1)]
        ideals = values[1][j]
        assert A[0] == 1 and A[1] == ideals-m-1 and min(A) >= 0
        for k in (D//2+1, D//2+2):
            assert values[k][j] == sum(A[d]*comb(m+k-d,m) for d in range(k+1))
        terms = [F(a, comb(m-1,d)) for d,a in enumerate(A)]
        E, O = sum(terms[::2]), sum(terms[1::2])
        L = (E-O)/m
        p = [sum(a*b for a,b in zip(A,col)) for col in
             zip(*(basis(m,d) for d in range(D+1)))]
        assert p[0] == 0 and sum(p) == factorial(m) and F(p[1], factorial(m)) == L
        bad = [k for k in range(1,m+1) if p[k] <= 0]
        if bad:
            c = [sum(a*comb(m-1-d,m-k) for d,a in enumerate(A))
                 for k in range(1,m+1)]
            print("NONPOSITIVE", lam, mu, [(k,F(p[k],factorial(m))) for k in bad],
                  "A", A, "strict chains", c)
        out.append(dict(u=u, rows=rows, lam=lam, mu=tuple(filter(None,mu)), m=m,
                        ideals=ideals, score=F(A[1],m-1), extra=extra_common,
                        E=E, O=O, ratio=O/E, L=L, bad=bad))
    return out

all_cases = []
for u in (10,12,14,16):
    all_cases.extend(run(u))
strict = [s for s in all_cases if s["extra"]]
capped = [s for s in strict if s["ideals"] <= 30000]
top = sorted(capped, key=lambda s:(-s["score"],s["u"],s["rows"]))[:8]

for label, group in [("requested eight",top), ("all under cap",capped),
                     ("full family, extra common",strict),
                     ("full family, endpoints also count",all_cases)]:
    w = max(group,key=lambda s:s["ratio"])
    mn = min(group,key=lambda s:s["L"])
    print(label, "shapes",len(group), "positive-degree coefficients",sum(s["m"] for s in group),
          "nonpositive",sum(len(s["bad"]) for s in group))
    print("largest O/E:", w)
    print("1-O/E =",1-w["ratio"], "approx",float(1-w["ratio"]))
    print("minimum L:", mn["L"], "at",mn["u"],mn["rows"])
for u in (10,12,14,16):
    for maxima in (4,5):
        group = [s for s in strict if s["u"] == u and len(s["rows"]) == maxima]
        w = max(group,key=lambda s:s["ratio"])
        print("u, maxima, shapes, minimum L, smallest 1-O/E (approx):",
              u,maxima,len(group),min(s["L"] for s in group),f'{float(1-w["ratio"]):.5e}')
```
