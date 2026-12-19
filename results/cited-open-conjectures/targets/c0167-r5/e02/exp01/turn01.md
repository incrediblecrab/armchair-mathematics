```python
from math import isqrt
import sympy as sp

D = 10**14
x = sp.Symbol("x")

def certificate(q, k):
    sizes = [1, q-1, 1, k, 1, q-2-k]  # left port, left rest, v, S, right port, right rest
    cells = [i for i in range(6) if sizes[i]]
    def neighbors(i, j):
        if i == j:
            return sizes[j] - 1
        pair = tuple(sorted((i, j)))
        joined = ((i < 2) == (j < 2) and pair != (2, 3)) or pair == (0, 4)
        return sizes[j] if joined else 0
    Q = sp.Matrix([[neighbors(i, j) for j in cells] for i in cells])
    deg = {i: sum(neighbors(i, j) for j in cells) for i in cells}
    rlo = rhi = edges = 0
    for i in cells:
        for j in cells:
            if j < i:
                continue
            e = sizes[i] * neighbors(i, j) // (2 if i == j else 1)
            p = deg[i] * deg[j]
            h = isqrt((D*e)**2 // p)
            rlo += h
            rhi += h + int(h*h*p != (D*e)**2)
            edges += e
    assert edges == q*(q-1) - k + 1
    roots = Q.charpoly(x).as_poly().intervals(eps=sp.Rational(1, D))
    roots.append(((sp.Integer(-1), sp.Integer(-1)), 2*q-len(cells)))
    assert sum(m for _, m in roots) == 2*q
    pos = 2
    for (lo, hi), m in sorted(roots, reverse=True):
        if pos <= m:
            break
        pos -= m
    # Integer endpoints: gap belongs to [gl/D, gu/D].
    gl = rlo - D - int(sp.ceiling(D*hi))
    gu = rhi - D - int(sp.floor(D*lo))
    sep = q - sp.Rational(k, q-1)
    return gl, gu, hi + 1 < sep < sp.Rational(rlo, D)

grid = {(q, k) for q in range(3, 49) for k in range(1, q-1)}
rows = []
for q in (100, 10_000, 1_000_000):
    for k in (1, isqrt(q), q//4, q//2, 9*q//10, q-2):
        grid.add((q, k))
        rows.append((q, k))

result = {p: certificate(*p) for p in sorted(grid)}
bad = [p for p, (lo, hi, _) in result.items() if lo <= 0]
print("pairs:", len(result), "nonpositive or unresolved lower endpoints:", bad[:20])
print("pairs certified with lambda2+1 < q-k/(q-1) < R:",
      sum(int(bool(v[2])) for v in result.values()))
print("gap interval endpoints, common denominator", D)
for p in rows:
    print(*p, *result[p][:2])
```
