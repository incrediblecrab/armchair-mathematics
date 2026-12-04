```python
from collections import Counter, defaultdict, deque
from itertools import combinations_with_replacement
from pathlib import Path

n = 8
def blocks(mask):
    cuts = [0] + [i for i in range(1, n) if mask & (1 << (i-1))] + [n]
    return tuple(b-a for a, b in zip(cuts, cuts[1:]))

def dual(p):
    return tuple(sorted(b[::-1] for b in p))

def canon(p):
    p = tuple(sorted(p))
    return min(p, dual(p))

def orientations(p):
    yield "", p
    if dual(p) != p:
        yield "D", dual(p)

def zero_sum(p):
    return sum(b[-1] for b in p)

def complement_equal_rank(p):
    assert zero_sum(p) == n
    return tuple(sorted(b[:-1][::-1] + b[-1:] for b in p))

def search(start):
    queue = deque([(start, ())])
    seen = {start}
    while queue:
        p, path = queue.popleft()
        for d, q in orientations(p):
            z = zero_sum(q)
            if z > n:
                return path + (d + "C",), 2*n-z, len(seen)
            # Strict starting boundaries are interior in their gap variables.
            # The positive-endpoint case gives these candidate neutral edges.
            if z == n:
                r = complement_equal_rank(q)
                s = canon(r)
                if s not in seen:
                    seen.add(s)
                    queue.append((s, path + (d + "C" + ("D" if s != r else ""),)))
    return None, None, len(seen)

parts = sorted(blocks(m) for m in range(128))
cost = {b: sum(x*(x-1)//2 for x in b) for b in parts}
totals, outcomes, sizes = Counter(), Counter(), Counter()
samples = {}
for p in combinations_with_replacement(parts, 3):
    g = sum(map(len, p))-3
    if g not in (12, 13) or sum(cost[b] for b in p) != 12 or p != canon(p):
        continue
    totals[g] += 1
    path, rank, visited = search(p)
    key = (g, len(path) if path else -1, rank or 0)
    outcomes[key] += 1
    if path:
        samples.setdefault(key, (p, path))
    else:
        sizes[g, visited] += 1

print("Universe before strictness and prior SAT filters:", sorted(totals.items()))
print("(gaps, complements including final drop [-1=no drop], final rank): count")
for k, v in sorted(outcomes.items()):
    print(k, v, samples.get(k, ""))
print("Closed non-dropping component sizes:", sorted(sizes.items()))
print("Local orbit-list candidates:", sorted(p.name for p in Path(".").iterdir()
      if p.is_file() and any(k in p.name.lower() for k in ("orbit","support","unresolved","s9"))))
```
