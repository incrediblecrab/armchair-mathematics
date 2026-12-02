```python
from functools import cache
import sympy as sp

V = 63
edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 2)]
adj = [0] * 6
for i, j in edges:
    adj[i] |= 1 << j
    adj[j] |= 1 << i

def connected(b):
    reached = b & -b
    while True:
        t = reached
        for i in range(6):
            if reached >> i & 1:
                t |= adj[i] & b
        if t == reached:
            return t == b
        reached = t

@cache
def partitions(b):
    if not b:
        return [()]
    out = []
    c = b
    while c:
        if c & (b & -b) and connected(c):
            out.extend((c,) + p for p in partitions(b ^ c))
        c = (c - 1) & b
    return out

types = sorted(
    (6 - len(p), z, p)
    for z in range(64)
    if all(adj[i] & z for i in range(6) if z >> i & 1)
    for p in partitions(V ^ z)
)
# pred[i][k] describes the rank-k flats below one fixed flat of type i.
pred = [[[] for _ in range(7)] for _ in types]
for i, (r, z, p) in enumerate(types):
    for j, (k, w, q) in enumerate(types):
        if k >= r or w & ~z:
            continue
        if all(not (c & ~z) or any(not (c & ~b) for b in p) for c in q):
            e = sum(c.bit_count() - 1 for c in q if not (c & ~z))
            pred[i][k].append((j, e))

def evaluate(m):
    top = types.index((6, V, ())) if m >= 2 else types.index((5, 0, (V,)))
    r = types[top][0]
    weights = [m**e for e in range(6)]

    @cache
    def flags(i, mask):
        if not mask:
            return 1
        k = mask.bit_length()
        rest = mask ^ (1 << (k - 1))
        return sum(weights[e] * flags(j, rest) for j, e in pred[i][k])

    beta = [flags(top, t) for t in range(1 << (r - 1))]
    assert beta[1] == len(edges) * m
    for bit in range(r - 1):
        for t in range(len(beta)):
            if t >> bit & 1:
                beta[t] -= beta[t ^ (1 << bit)]
    g = [0] * ((r - 1) // 2 + 1)
    for s in range(1 << (r - 2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[(len(beta) - 1) ^ s]

    # Independent polynomial check using the characteristic-kernel
    # incidence recurrences, Propositions 4.6 and 4.7.
    for x in (0, 2, 3, 4, 5, 6):
        F = []
        for i, (k, _, _) in enumerate(types[:top + 1]):
            F.append(1 if k == 0 else -sum(
                (-1)**(k-h) * sum(x**a for a in range(k-h+1))
                * sum(weights[e] * F[j] for j, e in pred[i][h])
                for h in range(k)
            ))
        H = F[top] + sum(
            (-x)**(r-h) * sum(weights[e] * F[j] for j, e in pred[top][h])
            for h in range(r)
        )
        assert H == sum(v * x**a * (1+x)**(r-1-2*a) for a, v in enumerate(g))
    flags.cache_clear()
    return tuple(g)

print("Unlabelled types by rank (m>=2):", [sum(t[0] == k for t in types) for k in range(7)])
print("m=1 (rank 5), gamma:", evaluate(1))
rows = []
for m in range(2, 13):
    a, b, c = evaluate(m)
    rows.append((a, b, c, b*b - 4*a*c))
print("m, g0, g1, g2, D:")
for m, row in enumerate(rows, 2):
    print(m, *row)

u = sp.symbols("u")  # u = m-2
def interpolate_column(j, degree):
    p = sp.Poly(sp.interpolate([(i, rows[i][j]) for i in range(degree+1)], u), u)
    assert all(p.eval(i) == row[j] for i, row in enumerate(rows))
    return p

A, B, C = [interpolate_column(j, 5) for j in range(3)]
D = interpolate_column(3, 10)
assert D == B*B - 4*A*C
for name, p in zip(("g0", "g1", "g2", "D"), (A, B, C, D)):
    print(name, "coefficients in ascending powers of m-2:", p.all_coeffs()[::-1])
print("D roots on [2,infinity) in m:", D.count_roots(0, sp.oo))
for d in range(1, 65):
    # A negative value of Gamma(-1/d) separates its two roots.
    sep = d*B - d*d*A - C
    if sep.eval(0) > 0 and all(v >= 0 for v in sep.all_coeffs()):
        print("Separator d =", d, "; coefficients of -d^2 Gamma(-1/d):",
              sep.all_coeffs()[::-1])
        break
```
