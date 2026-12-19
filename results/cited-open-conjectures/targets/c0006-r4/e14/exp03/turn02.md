```python
from itertools import combinations
from collections import Counter

n = 31
mask = int("a673cf9f9fcff3fe7fe7ff3ffcfff9fff9fffcffff3fffe7fffe7ffff3ffffcfffff9fffff9fffffcffffff3fffffe3ffffffffffffe1ffffffc", 16)
pairs = list(combinations(range(1, n + 1), 2))
assert mask.bit_length() <= len(pairs)
red = {e for t, e in enumerate(pairs) if (mask >> t) & 1}
band_red = {(i, j) for i, j in pairs if j - i >= 3}
print("Starting with gaps >= 3 red and gaps <= 2 blue:")
print("change to blue:", sorted(band_red - red))
print("change to red:", sorted(red - band_red))

# Enumerate increasing red paths directly, independent of the matrix-power check.
ends = Counter()
def extend(start, last, remaining):
    if remaining == 0:
        ends[start, last] += 1
        return
    for v in range(last + 1, n - remaining + 2):
        if (last, v) in red:
            extend(start, v, remaining - 1)

for start in range(1, n - 10 + 1):
    extend(start, start, 10)
mc = sum(count for e, count in ends.items() if e in red)
ap = sum(all(e not in red for e in ((a, d), (b, d), (b, c)))
         for a, b, c, d in combinations(range(1, n + 1), 4))
print("red ten-edge paths by endpoints:", sorted(ends.items()))
print("red edges:", len(red), "red MC11:", mc, "blue AP4:", ap)
assert sum(ends.values()) == 20 and mc == ap == 0
```
