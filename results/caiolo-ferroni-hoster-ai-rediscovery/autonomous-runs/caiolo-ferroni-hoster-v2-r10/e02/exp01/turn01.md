```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

t = sp.symbols("t")

def spike(r):
    d = r - 1
    N = 1 << d
    topbit = 1 << (d - 1)
    # S_i: i single legs; B_i: i whole legs; C: an odd full transversal.
    types = [(a, i) for a in ("S", "B") for i in range(1, r-1)] + [("C", r)]
    ranks = {(a, i): (i if a == "S" else i+1 if a == "B" else d)
             for a, i in types}
    byrank = {j: [X for X in types if ranks[X] == j] for j in range(1, r)}
    E = ("E", r)

    def below(X, Y):
        a, i = X
        b, m = Y
        if b == "E":
            if a == "C":
                return 1 << (r-1)
            return comb(r, i) * (2**i if a == "S" else 1)
        if b == "B":
            return comb(m, i) * (2**i if a == "S" else 1) if a != "C" else 0
        return comb(m, i) if a == "S" else 0

    @cache
    def flags(Y, mask):
        if not mask:
            return 1
        j = mask.bit_length()
        rest = mask ^ (1 << (j-1))
        return sum(n * flags(X, rest) for X in byrank[j] if (n := below(X, Y)))

    f = [flags(E, mask) for mask in range(N)]
    df = [0] * N
    for mask in range(topbit, N):
        lower = mask ^ topbit
        j = lower.bit_length()
        inside = flags(("S", j), lower ^ (1 << (j-1))) if j else 1
        df[mask] = comb(r, j) * (r-j-1) * inside

    def gamma(f):
        beta = f.copy()
        for i in range(d):
            bit = 1 << i
            for mask in range(N):
                if mask & bit:
                    beta[mask] -= beta[mask ^ bit]
        g = [0] * (1 + d//2)
        for S in range(topbit):
            if not (S & (S << 1)):
                g[S.bit_count()] += beta[(N-1) ^ S]
        return g

    return gamma(f), gamma(df)

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_counts(p):
    q = p.sqf_part()
    seq = q.sturm()
    left = variations([(-1)**h.degree() * h.LC() for h in seq])
    zero = variations([h.eval(0) for h in seq])
    right = variations([h.LC() for h in seq])
    return q.degree(), left-zero, left-right

for r in (7, 9):
    g, delta = spike(r)
    K = 1 << (r-1)
    def poly(k):
        return sp.Poly.from_list([a+k*b for a, b in reversed(list(zip(g, delta)))], t)
    print("rank", r, "G0 ascending", g, "D ascending", delta)
    hist = Counter()
    for k in range(K+1):
        p = poly(k)
        assert p.eval(0) > 0
        c = sturm_counts(p)
        hist[c] += 1
        if c[1] != c[0]:
            print("FIRST FAILURE", r, k, p.as_expr(), "counts", c)
            break
    print("counts (square-free degree, distinct negative, distinct real):", dict(hist))
    if sum(hist.values()) != K+1 or set(hist) != {(len(g)-1,)*3}:
        continue

    endpoints = [poly(0), poly(K)]
    boxes = [[box for box, mult in p.intervals(eps=sp.Rational(1, 10**6))]
             for p in endpoints]
    probes = []
    for i in range(len(g)-2):
        lo = max(B[i][1] for B in boxes)
        hi = min(B[i+1][0] for B in boxes)
        if lo >= hi:
            break
        for den in range(1, 10001):
            u = sp.Rational(sp.ceiling(hi*den)-1, den)
            if lo < u < hi:
                probes.append(u)
                break
    print("common interior probes:", probes)
    for u in probes + [0]:
        print("t =", u, "endpoint values =", [p.eval(u) for p in endpoints])
```
