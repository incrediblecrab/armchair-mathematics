```python
from itertools import combinations, product
from collections import Counter, defaultdict

# TL is the low-out -> high-in block.  BR transposed has the same
# prescribed row sums.  Index both by the demands left for the heavy block.
rows = [[m for m in range(16) if m.bit_count() == w] for w in (2, 2, 3, 3)]
blocks = defaultdict(list)
for a in product(*rows):
    demand = tuple(4 - sum((r >> j) & 1 for r in a) for j in range(4))
    blocks[demand].append(a)

hist = Counter()
heavy_by_type = Counter()
for cells in combinations(range(16), 6):
    h = tuple(sum(1 << (x % 4) for x in cells if x // 4 == i) for i in range(4))
    rd = tuple(r.bit_count() for r in h)
    cd = tuple(sum((r >> j) & 1 for r in h) for j in range(4))
    mult = len(blocks.get(rd, ())) * len(blocks.get(cd, ()))
    if mult:
        hist[mult] += 1
        heavy_by_type[(tuple(sorted(rd)), tuple(sorted(cd)))] += mult

n = sum(w * c for w, c in hist.items())
print("labeled transition matrices:", n, "ordered pairs:", n*n)
print("feasible heavy blocks:", sum(hist.values()), "completion multiplicities:", sorted(hist.items()))
print("matrix totals by sorted heavy margins:", sorted(heavy_by_type.items()))
```
