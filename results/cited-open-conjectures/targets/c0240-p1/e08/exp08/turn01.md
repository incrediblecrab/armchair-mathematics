```python
from collections import Counter

L = (0, 1, 3, 4, 5, 7, 12, 13, 15)
R0 = (0, 1, 3, 8, 9, 11, 12, 13, 15)
blocks = [tuple((x+s) % 32 for x in X) for X in (L, R0) for s in range(32)]

# Every block occupies three residues mod 4, and within each occupied
# residue it occupies three distinct quotient residues mod 4.
v = (1, 2, 4, 7)
def column(x):
    a, b = v[x % 4], v[(x // 4) % 4]
    return sum(b << (3*i) for i in range(3) if (a >> i) & 1)

placements = {}
colors = {}
for j, block in enumerate(blocks):
    subsets = [(0, 0)]
    for x in block:
        subsets += [(h | (1 << x), c ^ column(x)) for h, c in subsets]
    assert len(subsets) == 512
    for h, c in subsets:
        placements[h] = placements.get(h, 0) | (1 << j)
        assert colors.setdefault(h, c) == c

weights = Counter(placements.values())
star_weights = [sum(w for p, w in weights.items() if (p >> j) & 1)
                for j in range(len(blocks))]

# Equal-colored distinct holes must have disjoint placement masks.
# Thus every pairwise compatible family uses each color at most once.
used = {}
for h, p in placements.items():
    c = colors[h]
    assert not (used.get(c, 0) & p)
    used[c] = used.get(c, 0) | p

lower, upper = max(star_weights), len(used)
print("blocks, distinct holes, weighted mask types:", len(blocks), len(placements), len(weights))
print("XOR columns in residue order, repeated twice:", [column(x) for x in range(16)])
print("star weights:", dict(Counter(star_weights)))
print("one-layer lower and upper bounds:", lower, upper)
assert lower == upper == 512
print("all delta: projection-product upper bound =", upper**2,
      "; fixed-block family size =", 2**18, "; density = 2^-46")
```
