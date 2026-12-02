```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import networkx as nx

p, q, K = 2**127 - 1, 2, 4
L = [None] + [pow(1 - pow(q, k, p), -1, p) for k in range(1, 96)]
U, V = "AABB", "ABAB"
seed = (U + U + V + V, U + V + U + V)

def code(g, v, parent=None):
    return tuple(sorted(code(g, u, v) for u in g[v] if u != parent))

@cache
def graft(w, a, b):
    if len(w) == 1:
        return a if w == "A" else b
    h = len(w) // 2
    return tuple(sorted((graft(w[:h], a, b), graft(w[h:], a, b))))

# Rows index the number of sources, columns the power of z=q^i.
def product(x, y):
    out = [[0] * (len(x[0]) + len(y[0]) - 1) for _ in range(K + 1)]
    for r, row in enumerate(x):
        for s in range(K + 1 - r):
            dest = out[r+s]
            for i, a in enumerate(row):
                if a:
                    for j, b in enumerate(y[s]):
                        dest[i+j] += a*b
    return [[v % p for v in row] for row in out]

@cache
def sources(t):
    one = [[1]] + [[0] for _ in range(K)]
    any_children = higher_children = one
    for child in t:
        lo, hi, _ = sources(child)
        either = [[(a+b) % p for a, b in zip(x, y)] for x, y in zip(lo, hi)]
        any_children = product(any_children, either)
        higher_children = product(higher_children, hi)

    width = len(any_children[0]) + 1
    lo = [[0] * width for _ in range(K + 1)]
    hi = [[0] * width for _ in range(K + 1)]
    total = [0] * (K + 1)
    for s in range(K + 1):
        for k in range(1, width):
            a = any_children[s][k-1]
            # With no lower parent, the root is a source exactly when all
            # children are higher. Multiply those cases by the source marker.
            b = a - higher_children[s][k-1]
            if s:
                b += higher_children[s-1][k-1]
            v = b * L[k] % p
            total[s] = (total[s] + v) % p
            # For an external parent i, sum root colors j<i or j>i:
            # sum_{j<i} q^{jk}=(1-z^k)L[k]; sum_{j>i} q^{jk}=z^k(L[k]-1).
            lo[s][k] = -v % p
            hi[s][k] = a * (L[k] - 1) % p
        lo[s][0] = total[s]
    return lo, hi, tuple(total)

assert sources(((),))[2] == (0, (L[1]**2 - L[2]) % p, 0, 0, 0)
for m in (3, 4, 5):
    types = sorted({code(g, v) for g in nx.nonisomorphic_trees(m) for v in g})
    first = Counter()
    four_product = 1
    for a, b in combinations(types, 2):
        x, y = [sources(graft(w, a, b))[2] for w in seed]
        assert x[:4] == y[:4]
        first[next((k for k in range(5) if x[k] != y[k]), ">4")] += 1
        four_product = four_product * (x[4]-y[4])**2 % p
        if m == 3:
            print("63 vertices, F by exact number of sources, 1..4; mod", p)
            print("UUVV:", x[1:], "UVUV:", y[1:])
    print("order", 16*m+15, "first unequal source count histogram:", dict(first),
          "product of squared four-source differences:", four_product)

# Independent ordinary integer coefficient check for the 63-vertex seed.
# No color > M contributes to a coefficient of weight <= M. Pack the
# coefficients in base 2^bits; unrestricted weak compositions bound each digit.
M, n = 80, 63
bits = comb(M+n-1, n-1).bit_length()
mask = (1 << (bits*(M+1))) - 1
digit = (1 << bits) - 1

@cache
def coefficients(t):
    children = [coefficients(u) for u in t]
    fixed = []
    for i in range(M + 1):
        f = 1
        for total, by_color in children:
            f = f * (total-by_color[i]) & mask
        fixed.append((f << (bits*i)) & mask)
    return sum(fixed), fixed

a, b = ((), ()), (((),),)  # P3 rooted at its middle, respectively an endpoint
x, y = [coefficients(graft(w, a, b))[0] for w in seed]
for k in range(M + 1):
    cx, cy = (x >> (bits*k)) & digit, (y >> (bits*k)) & digit
    if cx != cy:
        print("63-vertex seed: first unequal unrestricted integer coefficient",
              "weight", k, "UUVV", cx, "UVUV", cy, "difference", cx-cy)
        break
else:
    print("63-vertex seed: unrestricted integer coefficients agree through", M)
```
