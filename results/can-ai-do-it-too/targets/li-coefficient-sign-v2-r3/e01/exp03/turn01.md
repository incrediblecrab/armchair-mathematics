```python
from collections import defaultdict
from functools import cache
from itertools import groupby

def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

@cache
def pack(parts, capacities):
    if not parts:
        return True
    x = parts[0]
    for i, cap in enumerate(capacities):
        if cap < x:
            break
        if i and cap == capacities[i - 1]:
            continue
        new = list(capacities)
        new[i] -= x
        if pack(parts[1:], tuple(sorted(new, reverse=True))):
            return True
    return False

def spider_realizes(p, arms):
    # Choose the hub block. Each other block lies in one arm.
    # Conversely, pack assigned blocks from each tip inward; all
    # leftover vertices form a connected block of the chosen size.
    for i, x in enumerate(p):
        if i and x == p[i - 1]:
            continue
        if pack((p[:i] + p[i+1:])[::-1], arms):
            return True
    return False

def notation(p):
    return " ".join(f"{x}^{len(list(g))}" for x, g in groupby(p))

for n in (26, 34, 38):
    small = [p for p in partitions(n) if len(set(p)) <= 2]
    small.sort(key=lambda p: (len(p) != 2, p[-1] - p[0], len(p), p))
    s = n // 2 - 1
    failures = defaultdict(list)
    survivors = []
    total = excluded = 0

    for c in range(1, s // 3 + 1):
        for b in range(c, (s - c) // 2 + 1):
            a = s - b - c
            arms = (2*a, 2*b, 2*c, 1)
            total += a - 1
            missing = next((p for p in small if not spider_realizes(p, arms)), None)
            if missing is None:
                survivors.append((a, b, c))
            else:
                # The modification preserves the four hub-component sizes.
                # Any partition on it would supply a packing on the spider.
                failures[missing].append((b, c))
                excluded += a - 1

    print(f"n={n}: {excluded}/{total} modifications excluded by spider filter")
    print("Missing type -> (b,c); a=n/2-1-b-c; witness applies to every 1<=j<a")
    for p, pairs in failures.items():
        print(notation(p), "->", pairs)
    print("Triples requiring direct modified-tree tests:", survivors)
    pack.cache_clear()
```
