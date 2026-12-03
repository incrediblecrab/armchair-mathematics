```python
from collections import Counter
from itertools import combinations
from math import comb

# Independent check from the tree definitions: enumerate plane shapes in
# preorder, then assign two vertices label 2 and the other nonroot vertices 1.
def shapes(parents, n):
    if len(parents) == n + 1:
        yield parents
        return
    p = len(parents) - 1
    while p >= 0:
        yield from shapes(parents + (p,), n)
        p = parents[p]

counts = Counter()
valid = 0
for par in shapes((-1,), 10):
    children = [[] for _ in par]
    level = [0] * len(par)
    for v in range(1, len(par)):
        children[par[v]].append(v)
        level[v] = level[par[v]] + 1
    ee_vertices = [v for v in range(11) if level[v] % 2 == 0]
    ee = sum(len(children[v]) % 2 == 0 for v in ee_vertices)
    oe = sum(len(children[v]) % 2 == 0 for v in range(11) if level[v] % 2)
    for u, v in combinations(range(1, 11), 2):
        twos = {u, v}
        if any(c not in twos for p in twos for c in children[p]):
            continue
        if any(a in twos and b not in twos
               for siblings in children for a, b in zip(siblings, siblings[1:])):
            continue
        valid += 1
        if ee // 2 == 1:
            old_ee = sum(sum(c not in twos for c in children[p]) % 2 == 0
                         for p in ee_vertices if p not in twos)
            counts[old_ee // 2, oe // 2] += 1

assert valid == (comb(16, 8) // 9) * (2 * 9 + comb(9, 2))
print("M=(8,2), total trees:", valid, "output row i=1")
for k in sorted({k for k, j in counts}):
    c = [counts[k, j] for j in range(5)]
    assert c == c[::-1]
    A = c[0]
    B = c[1] - 4*A
    C = c[2] - 6*A - 2*B
    print("predecessor", k, "coefficients ascending", c,
          "Q descending", (A, -B, C), "Q(0), Q(8):", C, 64*A-8*B+C)
    assert C > 0 and 64*A-8*B+C < 0 and (A > 0 or (A == 0 and B > 0))

small = (4096 + 126976 + 2, 8184 + 253952, 15024 + 815104)
large = (8, 16, 2*(63 + 104 + 294 + 305))
print("rows by 1,2,3 nonzero contributions: small", small, "total", sum(small),
      "large", large, "total", sum(large))
```
