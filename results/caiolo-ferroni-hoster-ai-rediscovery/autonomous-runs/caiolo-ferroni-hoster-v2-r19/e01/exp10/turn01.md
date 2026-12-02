```python
from functools import cache
from itertools import accumulate, combinations
from math import comb, factorial, gcd
import sympy as sp

N, E, U = range(3)

@cache
def W(k, a, i):
    if i < 0 or i > a:
        return 0
    if not a:
        return 1
    return (k + i) * W(k, a - 1, i) + W(k, a - 1, i - 1)

@cache
def H(a, b, s):
    if a > b:
        return H(b, a, s)
    if a == b == 0 and s == U:
        return (1,)
    assert s != N or a + b > 0
    r = a + b + int(s != U)
    diff = [0] * (r + 2)
    for i in range(a + 1):
        for j in range(b + 1):
            p1 = W(1, a, i) * W(1, b, j)
            if s == U:
                counts = ((U, p1),)
            else:
                p2 = W(2, a, i) * W(2, b, j)
                p0 = W(0, a, i) * W(0, b, j) if s == N else 0
                counts = ((N, p0), (E, p2 - p0), (U, p1 - p0))
            for t, n in counts:
                d = r - i - j - int(t != U)
                if n == 0 or d == 0:
                    continue
                weight = n if d % 2 else -n
                for k, c in enumerate(H(i, j, t)):
                    z = c * weight
                    diff[k] += z
                    diff[k + d + 1] -= z
    h = list(accumulate(diff))[:r + 1]
    h[r] += (-1)**r
    assert h.pop() == 0 and h == h[::-1]
    # Independent constant-term check from the graph chromatic polynomial.
    merged = factorial(a) * factorial(b)
    adjacent = factorial(a + 1) * factorial(b + 1)
    assert h[0] == (adjacent - merged, adjacent, merged)[s]
    return tuple(h)

def direct_22():
    # Build every flat by graphic closure; apply Definitions 2.4, 2.8, 3.1.
    edges = sorted((set(combinations((0, 1, 2, 3), 2)) |
                    set(combinations((0, 1, 4, 5), 2))) - {(0, 1)})
    rank = {}
    for mask in range(1 << len(edges)):
        labels = list(range(6))
        for e, (u, v) in enumerate(edges):
            if mask >> e & 1:
                a, b = labels[u], labels[v]
                labels = [a if c == b else c for c in labels]
        flat = sum(1 << e for e, (u, v) in enumerate(edges) if labels[u] == labels[v])
        rank[flat] = 6 - len(set(labels))
    flats = sorted(rank, key=rank.get)
    top = flats[-1]
    hs = {top: (1,)}
    for s in reversed(flats[:-1]):
        row = {s: 1}
        h = [0] * (rank[top] - rank[s])
        for t in flats:
            if t == s or s & t != s:
                continue
            d = rank[t] - rank[s]
            below = [(w, m) for w, m in row.items() if w & t == w]
            row[t] = -sum(m for w, m in below)
            num = [0] * (d + 1)
            for w, m in below + [(t, row[t])]:
                num[rank[w] - rank[s]] += (-1)**d * m
            assert sum(num) == 0
            for k, partial in enumerate(accumulate(num[:-1])):
                for j, c in enumerate(hs[t]):
                    h[k + j] -= partial * c
        hs[s] = tuple(h)
    return len(flats), hs[0]

def primitive(p):
    g = gcd(*p)
    return [v // g for v in p]

def sturm(ascending):
    # Positive rescalings only: pseudo-remainders have the Euclidean signs.
    x = sp.Symbol("x")
    f = sp.Poly.from_list(list(reversed(ascending)), x, domain=sp.ZZ)
    p = primitive([int(c) for c in f.sqf_part().all_coeffs()])
    degree = len(p) - 1
    seq = [p]
    if degree:
        q = primitive([v * (degree - i) for i, v in enumerate(p[:-1])])
        seq.append(q)
        while len(q) > 1:
            r = p[:]
            while len(r) >= len(q):
                c = r[0] if q[0] > 0 else -r[0]
                r = [v * abs(q[0]) for v in r]
                for i, v in enumerate(q):
                    r[i] -= c * v
                while r and not r[0]:
                    r.pop(0)
            assert r
            p, q = q, primitive([-v for v in r])
            seq.append(q)
    def variations(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (degree,
            variations(p[0] * (-1)**(len(p)-1) for p in seq),
            variations(p[-1] for p in seq),
            variations(p[0] for p in seq))

def gamma(h):
    d = len(h) - 1
    rest, g = list(h), []
    for i in range(d // 2 + 1):
        c = rest[i]
        g.append(c)
        for j in range(d - 2*i + 1):
            rest[i+j] -= c * comb(d - 2*i, j)
    assert not any(rest)
    while g[-1] == 0:
        g.pop()
    return g

nf, direct = direct_22()
assert direct == H(2, 2, N)
print("Direct incidence-inverse check (2,2): flats, H ascending =", nf, direct, flush=True)
print("Sturm tuple = (squarefree degree, V(-infinity), V(0), V(+infinity))")
for a, b in [(2, 2), (2, 6), (2, 10)]:
    h = H(a, b, N)
    print("sample", (a, b), "H ascending =", h, "Sturm(H) =", sturm(h), flush=True)

pairs = sorted({(a, b) for a in range(2, 16) for b in range(a, 31-a)} |
               {(a, b) for a in range(2, 6) for b in range(a, 51)},
               key=lambda ab: (sum(ab), ab))
tested = repeated = 0
for a, b in pairs:
    h = H(a, b, N)
    g = gamma(h)
    deg, vm, v0, vp = sturm(g)
    # H=(1+x)^d gamma(x/(1+x)^2). Each negative gamma root
    # gives two distinct negative roots, with any spare degree at -1.
    if vm - v0 != deg:
        print("FLAG", (a, b), "H ascending =", h, "Sturm(H) =", sturm(h),
              "gamma ascending =", g, "Sturm(gamma) =", (deg, vm, v0, vp), flush=True)
        break
    repeated += int(deg < len(g)-1 or a+b - 2*(len(g)-1) > 1)
    tested += 1
else:
    print("All", tested, "pairs certified strictly negative-rooted;",
          repeated, "polynomials with repeated roots. Domain: 2<=a<=b, a+b<=30,"
          " union 2<=a<=5, a<=b<=50.", flush=True)
```
