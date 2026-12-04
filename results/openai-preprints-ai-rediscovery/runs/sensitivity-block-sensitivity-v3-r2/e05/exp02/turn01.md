```python
from functools import reduce
from operator import xor

# H(a,b,c,d) = (a xor d, b xor d, c xor d), little-endian bit order.
H = [1, 2, 4, 7]
def g(z):
    a, b, c = [1 - 2*((z >> i) & 1) for i in range(3)]
    q2 = a*b + b*c + c - a
    assert abs(q2) == 2
    return int(q2 < 0)

blocks = [(1,), (2,), (0, 3)]  # indices into H, not syndromes
assert len(set(i for B in blocks for i in B)) == sum(map(len, blocks))
T = [tuple(H[i] for i in B) for B in blocks]
assert g(0) == 0 and all(g(reduce(xor, B, 0)) == 1 for B in T)
rows = [sum(g(z) != g(z ^ h) for h in H) for z in range(8)]
assert max(rows) == 2
print("cap-2 control:", [g(z) for z in range(8)], "private types:", T,
      "row sensitivities:", rows)

# Try a translation-teaching certificate: among remaining shifts retain
# the smaller nonempty label class. Translate the eventual survivor to 0.
remaining = list(range(8))
probes = []
while len(remaining) > 1:
    z = next(z for z in range(8) if len({g(z ^ t) for t in remaining}) > 1)
    bins = [[t for t in remaining if g(z ^ t) == b] for b in (0, 1)]
    remaining = min(bins, key=len)
    probes.append(z)
probes = [z ^ remaining[0] for z in probes]
assert all(any(g(z) != g(z ^ h) for z in probes) for h in range(1, 8))
print("cover of all nonperiod directions by syndrome rows:", probes)
```
