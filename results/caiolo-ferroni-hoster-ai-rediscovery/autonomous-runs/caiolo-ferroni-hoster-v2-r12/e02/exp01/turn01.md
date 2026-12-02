```python
from math import comb, prod
import sympy as sp

y = sp.Symbol("y")
qs = (31, 61, 127)

def vertex(r, q, h):
    # h=0 denotes the uniform vertex; otherwise all N blocks have size h.
    k, n, N = r - 1, q*q, q**(r-1)
    ordinary = comb(n, k) - (N * comb(h, k) if h else 0)
    assert ordinary >= 0
    incidence = [ordinary * comb(k, j) + (N * comb(h, j) if h else 0)
                 for j in range(k)]
    beta = []
    for mask in range(1 << k):
        lower = [i for i in range(1, k) if mask & (1 << (i-1))]
        j = lower[-1] if lower else 0
        below = prod(comb(b, a) for a, b in zip(lower, lower[1:]))
        pairs = incidence[j] if mask & (1 << (k-1)) else comb(n, j)
        beta.append(below * pairs)
    for i in range(k):
        bit = 1 << i
        for mask in range(1 << k):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    assert min(beta) >= 0
    g = [0] * (k//2 + 1)
    for S in range(1 << (k-1)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[((1 << k)-1) ^ S]
    assert g[0] == comb(n-1, k) - (N * comb(h-1, k) if h else 0)
    return sp.Poly.from_list(g, y, domain=sp.ZZ)

def strict_certificate(keys, polys, roots):
    d = polys[keys[0]].degree()
    for key in keys:
        boxes = roots[key]
        if len(boxes) != d or any(m != 1 for _, m in boxes):
            return None
        if boxes[-1][0][1] >= 0:
            return None
    cuts = []
    for i in range(d-1):
        left = max(roots[key][i][0][1] for key in keys)
        right = min(roots[key][i+1][0][0] for key in keys)
        if left >= right:
            return None
        den = 1
        while True:
            num = sp.ceiling(right * den) - 1
            if num > left * den:
                cuts.append(sp.Rational(num, den))
                break
            den *= 2
    cuts.append(sp.Integer(0))
    minima = [min(polys[key].LC() for key in keys)]
    for i, cut in enumerate(cuts, 1):
        minima.append(min((-1)**(d-i) * polys[key].eval(cut) for key in keys))
    assert min(minima) > 0
    return cuts, minima

for r in (9, 11):
    polys = {(q,h): vertex(r, q, h) for q in qs
             for h in (0, q, r, (q+1)//2, q-1)}
    boxes = {key: p.intervals(eps=sp.Rational(1, 2**18))
             for key, p in polys.items()}
    keys = list(polys)
    cert = strict_certificate(keys, polys, boxes)
    print("rank", r, "distinct vertices tested", len(keys))
    if cert is not None:
        print("all q and all sizes: cuts ending at 0 =", cert[0])
        print("min LC, then min signed evaluations =", cert[1])
    else:
        for q in qs:
            for ell in (r, (q+1)//2, q-1):
                triangle = [(q,0), (q,q), (q,ell)]
                cert = strict_certificate(triangle, polys, boxes)
                print("triangle", (r,q,ell), "certificate", cert)
                if cert is None:
                    for key in triangle:
                        print("vertex", key, polys[key].all_coeffs(), boxes[key])
```
