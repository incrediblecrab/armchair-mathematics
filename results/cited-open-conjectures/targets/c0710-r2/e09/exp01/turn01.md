```python
from collections import Counter
from itertools import combinations

# Coordinates 0,...,6 represent the nonzero vectors 1,...,7 of F_2^3.
lines = sorted(sum(1 << (i-1) for i in t)
               for t in combinations(range(1, 8), 3) if t[0] ^ t[1] ^ t[2] == 0)
diffs = Counter(x ^ y for x, y in combinations(lines, 2))
assert len(lines) == 7 and all(e.bit_count() == 4 for e in diffs)
used = {e: {x & e for x in lines} for e in diffs}
assert all(len(p) == 7 for p in used.values())
extras = [x for x in range(128) if all((x & e) not in p for e, p in used.items())]

def compatible(x, y):
    return all((x ^ y) & e for e in diffs)

counts = Counter()
best = []
def visit(chosen, remaining):
    global best
    counts[len(chosen)] += 1
    if len(chosen) > len(best):
        best = chosen
    for i, x in enumerate(remaining):
        visit(chosen + [x], [y for y in remaining[i+1:] if compatible(x, y)])

visit([], extras)
print("Fano line masks:", lines)
print("difference masks and multiplicities:", sorted(diffs.items()))
print("eligible extra masks:", extras)
print("compatible extra subsets by size:", sorted(counts.items()))
print("maximum extras:", len(best), "witness:", best)
```
