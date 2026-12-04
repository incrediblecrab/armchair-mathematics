```python
from collections import Counter
from itertools import product

edges = list(product(range(2), repeat=3))
vertices = list(product(range(3), range(2)))
incident = [[e for e, t in enumerate(edges) if t[part] == v]
            for part, v in vertices]

# Expand over the integers first. The first two vertices belong to part A,
# so only their choices contribute x variables.
expanded = Counter()
for choices in product(*incident):
    y_exp = tuple(choices.count(e) for e in range(len(edges)))
    x_pair = choices[:2]
    expanded[y_exp, x_pair] += 1
assert sum(expanded.values()) == 4**6
assert max(max(d) for d, _ in expanded) == 3

poly = {m: c % 3 for m, c in expanded.items() if c % 3}
sizes = [len(poly)]
for e in range(len(edges)):
    poly = {m: t for m, c in poly.items()
            if (t := c * (1 - m[0][e]**2) % 3)}
    sizes.append(len(poly))

at_one = Counter()
for (d, (i, j)), c in poly.items():
    assert d == tuple(3 * (e in (i, j)) for e in range(len(edges)))
    at_one[edges[i], edges[j]] += c
at_one = {m: c % 3 for m, c in at_one.items() if c % 3}
expected = {((0, b, c), (1, 1-b, 1-c)): 1 for b, c in product(range(2), repeat=2)}
assert at_one == expected

print("Expanded choices:", sum(expanded.values()))
print("Nonzero support before and after each Euler projector:", sizes)
for (u, v), coeff in sorted(at_one.items()):
    print(f"{coeff} * x_{''.join(map(str,u))} * x_{''.join(map(str,v))}")
```
