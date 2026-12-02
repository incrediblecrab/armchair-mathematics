```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
import networkx as nx

def root_code(g, v, parent=None):
    return tuple(sorted(root_code(g, w, v) for w in g[v] if w != parent))

roots = {}
for n in range(4, 10):
    roots[n] = sorted({root_code(g, v)
                       for g in nx.nonisomorphic_trees(n) for v in g})
counts = [len(roots[n]) for n in range(4, 10)]
assert counts == [4, 9, 20, 48, 115, 286]
small = sum((roots[n] for n in range(4, 7)), [])
large = sum((roots[n] for n in range(7, 10)), [])
print("rooted counts, orders 4 through 9:", counts)

# At q=1/2, summing z^k over parent colors z=2^-i gives u[k].
u = [None] + [Fraction(2**k, 2**k - 1) for k in range(1, 33)]

@cache
def message(t):
    # For root color i, P(2^-i) is the weight with that root color fixed.
    # The message to a parent of color i is the total minus P(2^-i).
    p = [0, 1]
    for child in t:
        m = message(child)
        prod = [0] * (len(p) + len(m) - 1)
        for j in range(1, len(p)):
            for k, x in enumerate(m):
                prod[j + k] += p[j] * x
        p = prod
    total = sum(p[k] * u[k] for k in range(1, len(p)))
    return (total, *(-v for v in p[1:]))

assert message(())[0] == 2 and message(((),))[0] == Fraction(8, 3)

# H(a,b) sums z*M_a(z)*M_b(z) over the new vertex's color.
h = {}
for a in small:
    ma = message(a)
    moments = [sum(x * u[1+i+j] for i, x in enumerate(ma)) for j in range(10)]
    for b in large:
        h[a, b] = sum(x*y for x, y in zip(message(b), moments))
assert all(x > 0 for x in h.values())

def switch(a, b, c, d):
    return tuple(sorted((a, b, tuple(sorted((c, d))))))

def path(n):
    t = ()
    for _ in range(n-1):
        t = (t,)
    return t

# Independent check of the determinant against both full 24-vertex trees.
a, d, b, c = path(4), ((),)*3, path(7), ((),)*6
delta = h[a,b]*h[d,c] - h[a,c]*h[d,b]
assert delta == message(switch(a,b,c,d))[0] - message(switch(a,c,b,d))[0]
print("end-rooted paths A4,B7; center-rooted stars D4,C7; determinant:", delta)

hist = Counter()
ties = []
for a, d in combinations(small, 2):
    groups = defaultdict(list)
    for b in large:
        r = h[a,b] / h[d,b]
        groups[r.numerator, r.denominator].append(b)
    hist[len(groups)] += 1
    for group in groups.values():
        for b, c in combinations(group, 2):
            ties.append((a, b, c, d))

print("cached H values:", len(h))
print("distinct ratios per (A,D) -> number of pairs:", dict(sorted(hist.items())))
print("switch choices:", comb(len(small), 2) * comb(len(large), 2))
print("zero determinants at 1/2:", len(ties))
for branches in ties[:20]:
    print("tie (A,B,C,D), nested tuples of children:", branches)
```
