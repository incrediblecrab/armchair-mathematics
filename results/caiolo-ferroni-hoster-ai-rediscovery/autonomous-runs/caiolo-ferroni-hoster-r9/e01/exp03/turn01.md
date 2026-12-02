```python
from functools import cache
from itertools import product
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

types = tuple(product(range(2), range(4), range(4)))
top = (1, 3, 3)

def gammas(q, p):
    one = q**0
    zero = 0 * q

    def gaussian(n, k, v):
        if k == 0 or k == n:
            return one
        # n <= 3, so every interior entry is [n choose 1].
        return sum((v**i for i in range(n)), zero)

    below = {}
    for t in types:
        h, a, b = t
        for s in types:
            g, c, d = s
            if s != t and g <= h and c <= a and d <= b:
                n = (gaussian(a, c, q) * gaussian(b, d, p)
                     * q**((h-g)*c) * p**((h-g)*d))
                below.setdefault((t, sum(s)), []).append((s, n))

    @cache
    def flags(t, mask, delete):
        if not mask:
            return one
        j = mask.bit_length()
        rest = mask ^ (1 << (j-1))
        return sum((n * flags(s, rest, delete)
                    for s, n in below.get((t, j), ())
                    if not (delete and s == (1, 0, 0))), zero)

    def gamma(r, delete):
        size = 1 << (r-1)
        beta = [flags(top, m, delete) for m in range(size)]
        for i in range(r-1):
            bit = 1 << i
            for m in range(size):
                if m & bit:
                    beta[m] = beta[m] - beta[m ^ bit]
        G = [zero] * ((r-1)//2 + 1)
        for s in range(size//2):  # stable subsets of [r-2]
            if not (s & (s << 1)):
                k = s.bit_count()
                G[k] = G[k] + beta[(size-1) ^ s]
        return G

    return gamma(7, True), gamma(6, False)

def disc(G):
    if len(G) == 3:
        a, b, c = G
        return b*b - 4*a*c
    a, b, c, d = G
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def summary(f):
    coeffs = list(f.values())
    return dict(degrees=tuple(f.degree(i) for i in range(f.ring.ngens)),
                terms=len(coeffs), min_nonzero=int(min(coeffs)),
                negative=sum(c < 0 for c in coeffs),
                constant=int(f.get((0,)*f.ring.ngens, 0)))

def symbolic(label, q, p):
    print(label)
    solved = True
    for op, G in zip(("delete", "truncate"), gammas(q, p)):
        D = disc(G)
        print(op, "disc:", summary(D),
              "negative gamma-coefficient counts:",
              [sum(c < 0 for c in g.values()) for g in G], flush=True)
        solved &= all(c > 0 for c in D.values()) and summary(D)["constant"] > 0
    return solved

R1, u = ring("u", ZZ)
symbolic("square line q=2+u, p=q^2", 2+u, (2+u)**2)
for q, p in ((2, 4), (3, 9), (2, 2), (2, 3), (2, 64)):
    for op, G in zip(("delete", "truncate"), gammas(q, p)):
        print((q, p), op, "G ascending:", G, "discriminant:", disc(G))

R2, u, v = ring("u,v", ZZ)
if not symbolic("independent q=2+u, p=2+v", 2+u, 2+v):
    symbolic("ordered sector q=2+u, p=q+v (symmetric in q,p)",
             2+u, 2+u+v)
```
