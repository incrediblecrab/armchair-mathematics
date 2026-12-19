```python
from itertools import combinations, product
from math import comb
from collections import Counter

# Order the sites as centroid, e, f, -e-f. Pair indices are distinct.
A = ((0, 0), (1, 0), (0, 1), (4, 4))
P = tuple(i for i, n in enumerate((14, 19, 19, 19)) for _ in range(n))
def tag(block):
    return (len(block) % 5,
            *(sum(A[P[j]][d] for j in block) % 5 for d in (0, 1)))

blocks, residual = [], []
for i in range(4):
    ids = [j for j, p in enumerate(P) if p == i]
    blocks.extend(tuple(ids[j:j+5]) for j in range(0, len(ids)-4, 5))
    residual.extend(ids[-4:])
assert len(blocks) == 11 and len(set(residual)) == 16

mixed = [b for b in combinations(residual, 5) if tag(b) == (0, 0, 0)]
shapes = Counter(tuple(sum(P[j] == i for j in b) for i in range(4)) for b in mixed)
masks = [sum(1 << j for j in b) for b in mixed]
partners = Counter(sum((u & v) == 0 for v in masks) for u in masks)
b, c = next((b, c) for b, c in combinations(mixed, 2) if set(b).isdisjoint(c))
blocks.extend((b, c))
assert len(blocks) == 13
assert len({j for block in blocks for j in block}) == 65
assert all(len(block) == 5 and tag(block) == (0, 0, 0) for block in blocks)
print("Residual five-pair zero shapes and indexed counts:", dict(shapes))
print("Number of disjoint partners per mixed block, histogram:", dict(partners))
print("Unordered disjoint mixed-block packings:", sum(k*v for k,v in partners.items())//2)
print("Explicit 13 disjoint blocks (zero-based pair indices):", blocks)

coef = comb(14, 4)*comb(10, 5) % 5
equal = []
for a,b,c in product(range(1,5), repeat=3):
    if (a+b+c)%5 == 1:
        gradient = tuple(coef*v % 5 for v in (b*c,a*c,a*b))
        if len(set(gradient)) == 1:
            equal.append(((a,b,c),gradient))
print("Multinomial coefficient mod 5 and time-only cases:", coef, equal)
```
