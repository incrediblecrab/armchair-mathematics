```python
from collections import Counter
from itertools import combinations
from math import comb

def strip_terms(r, k):
    lam = tuple(range(r, 0, -1))
    n, a = sum(lam), r - 3
    for kept in range(4):
        for I in combinations(range(r), kept):
            rows = set(range(r)).difference(I)
            cols = {lam[i] for i in rows}  # one-based column numbers
            eta = tuple(w - (i in rows) for i, w in enumerate(lam))
            shift = k * sum(comb(w, 2) for w in eta)
            e = Counter(range(1, n - a + 1))
            e[1] -= n
            # c_lam/c_eta times psi: switch c to c' on R minus C,
            # since psi is the product of b_eta/b_lam there.
            for shape, sign in ((lam, 1), (eta, -1)):
                for i, w in enumerate(shape):
                    for j in range(1, w + 1):
                        arm = w - j
                        leg = sum(v >= j for v in shape[i + 1:])
                        if i in rows and j not in cols:
                            h = k * (arm + 1) + leg
                        else:
                            h = k * arm + leg + 1
                        e[h] += sign
            yield len(rows) - a, shift, e

def mul_binomial(p, h):
    out = p + [0] * h
    for j, v in enumerate(p, h):
        out[j] -= v
    return out

def div_binomial_exact(p, h):
    p = p.copy()
    assert len(p) > h
    for j in range(h, len(p)):
        p[j] += p[j - h]
    assert not any(p[-h:]), ("nonzero polynomial remainder", h)
    return p[:-h]

def common_series_coeff(p, common, d):
    p = (p[:d + 1] + [0] * (d + 1))[:d + 1]
    for h, m in common.items():
        for _ in range(max(m, 0)):
            for j in range(d, h - 1, -1):
                p[j] -= p[j - h]
        for _ in range(max(-m, 0)):
            for j in range(h, d + 1):
                p[j] += p[j - h]
    return p[d]

def scan(r, k):
    terms = list(strip_terms(r, k))
    assert len(terms) == sum(comb(r, j) for j in range(4))
    hs = sorted(set().union(*(e.keys() for _, _, e in terms)))
    common = {h: min(e[h] for _, _, e in terms) for h in hs}
    groups = [[] for _ in range(4)]
    for j, shift, e in terms:
        p = [(-1)**j]
        for h in hs:
            for _ in range(e[h] - common[h]):
                p = mul_binomial(p, h)
        g = groups[j]
        g.extend([0] * max(0, shift + len(p) - len(g)))
        for d, v in enumerate(p, shift):
            g[d] += v

    p = [0] * max(map(len, groups))
    for g in groups:
        for d, v in enumerate(g):
            p[d] += v
    while p and not p[-1]:
        p.pop()
    assert p
    for h, m in common.items():
        for _ in range(max(m, 0)):
            p = mul_binomial(p, h)
    for h, m in common.items():
        for _ in range(max(-m, 0)):
            p = div_binomial_exact(p, h)

    lo = next(d for d, v in enumerate(p) if v)
    hi = len(p) - 1
    bad = next((d for d, v in enumerate(p) if v < 0), None)
    print("r,k", r, k, "support endpoints", (lo, hi),
          "endpoint coefficients", (p[lo], p[hi]), "interior zeros",
          p[lo:hi + 1].count(0), "minimum on interval", min(p[lo:]),
          "first negative", bad, flush=True)
    if bad is not None or (r, k) == (9, 13):
        d = lo if bad is None else bad
        parts = [common_series_coeff(g, common, d) for g in groups]
        assert sum(parts) == p[d]
        print("degree", d, "signed contributions in increasing strip size",
              parts, "sum", p[d], flush=True)

for r in (6, 7, 8, 9):
    for k in (2, 3, 7, 13):
        scan(r, k)
```
