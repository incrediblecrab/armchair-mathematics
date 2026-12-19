```python
from itertools import combinations

# The only surviving six-mask tuple at q=12, in edge order 01,02,03,12,13,23.
edges = list(combinations(range(4), 2))
masks = dict(zip(edges, (14,) * 6))
path = [(0, {1, 2, 3}), (0, {1, 2, 4}),
        (1, {4, 5, 6}), (1, {5, 6, 7}),
        (2, {7, 8, 9}), (2, {8, 9, 10})]

def adjacent(u, v):
    i, a = u
    j, b = v
    if i == j:
        return a != b
    return bool(masks[tuple(sorted((i, j)))] & (1 << len(a & b)))

actual = [(i + 1, j + 1) for i, j in combinations(range(6), 2)
          if adjacent(path[i], path[j])]
assert actual == [(i, i + 1) for i in range(1, 6)]
print("Ground symbols used:", sorted(set.union(*(a for _, a in path))))
print("All induced edges (path positions):", actual)
```
