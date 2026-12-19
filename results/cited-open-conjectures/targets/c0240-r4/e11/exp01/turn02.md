```python
from itertools import combinations_with_replacement
from math import gcd

n = 21
G = frozenset(range(n))
H = frozenset(range(0, n, 3))
R = frozenset(range(1, n, 3))
D = H | {1, 4, 10}
B = G - D

def shift(X, t):
    return frozenset((x + t) % n for x in X)

def subsets(X):
    out = [frozenset()]
    for x in sorted(X):
        out += [s | {x} for s in out]
    return set(out)

blocks = [shift(D, t) for t in range(n)]
holes = set().union(*(subsets(d) for d in blocks))
W = {x: frozenset(t for t, d in enumerate(blocks) if x <= d) for x in holes}
anchor = frozenset({0, 10})
P = W[anchor]
assert P == {0, 6, 9}
pool = {x for x in holes if len(W[x]) >= len(P) and W[x] & P}

maxima = [H | {r} for r in sorted(R)]
family = set().union(*(subsets(x) for x in maxima))
assert anchor in family and len(family) == 1024 and family <= pool
assert min(len(W[x]) for x in family) == 3

# Check the original intersection condition directly on every maximal pair.
pair_shifts = []
for x, y in combinations_with_replacement(maxima, 2):
    t = next(t for t in range(n) if shift(B, t) <= ((G - x) & (G - y)))
    pair_shifts.append((next(iter(x-H)), next(iter(y-H)), t))

extras = pool - family
lines = [blocks[t] & R for t in sorted(P)]
partners = []
for line, outside in zip(lines, (7, 13, 1)):
    assert outside in R - line
    xs = sorted((x for x in subsets(line) if len(x) >= 2),
                key=lambda x: (len(x), sorted(x)))
    for h, x in zip((0, 3, 6, 9), xs, strict=True):
        y = frozenset({h, outside})
        assert x in extras and y in family
        assert not any(x | y <= d for d in blocks)
        partners.append((x, y))
assert {x for x, _ in partners} == extras
assert len(set(y for _, y in partners)) == len(partners) == 12
orbit = {shift(frozenset(u*x % n for x in D), t)
         for u in range(n) if gcd(u, n) == 1 for t in range(n)}
print("D =", sorted(D), "B =", sorted(B), "labelled D in affine orbit =", len(orbit))
print("anchor =", sorted(anchor), "shifts =", sorted(P), "lines =", list(map(sorted, lines)))
print("pool, extras, disjoint conflicts, exact optimum in pool:",
      len(pool), len(extras), len(partners), len(family))
print("conflicts:", [(sorted(x), sorted(y)) for x, y in partners])
print("covering shifts (r,s,t) for maximal holes H+{r}, H+{s} (union notation):", pair_shifts)
```
