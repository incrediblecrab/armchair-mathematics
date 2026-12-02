```python
from collections import Counter
from functools import cache
from itertools import accumulate

n = 23
edges = [(v, v + 1) for v in range(1, 20)] + [(9, 21), (9, 22), (10, 23)]
adj = [[] for _ in range(n + 1)]
for u, v in edges:
    adj[u].append(v)
    adj[v].append(u)

# Count every edge-cut partition. The component containing v stays open
# until the edge to its parent is processed; all other sizes are final.
def cut_table(v, parent):
    table = Counter({(1, ()): 1})
    for u in adj[v]:
        if u == parent:
            continue
        child = cut_table(u, v)
        merged = Counter()
        for (a, A), x in table.items():
            for (b, B), y in child.items():
                merged[a + b, tuple(sorted(A + B))] += x * y
                merged[a, tuple(sorted(A + B + (b,)))] += x * y
        table = merged
    return table

counts = Counter()
for (a, A), multiplicity in cut_table(1, 0).items():
    counts[tuple(sorted(A + (a,)))] += multiplicity
assert sum(counts.values()) == 2 ** len(edges)

def partitions(total, least=1):
    if total == 0:
        yield ()
    for x in range(least, total + 1):
        for tail in partitions(total - x, x):
            yield (x,) + tail

types = set(partitions(n))
missing = sorted(types - counts.keys())
print("n, maximum degree:", n, max(map(len, adj)))
print("edge-cut partitions counted:", sum(counts.values()))
print("realized types / all types:", len(counts), "/", len(types))
print("first missing type:", next(iter(missing), None))

# Independently count no-one types by appending the last block.
weights = [1 + sum(u > 20 for u in adj[v]) for v in range(1, 21)]
forbidden = set(range(1, n)) - set(accumulate(weights))
pred = {}

@cache
def ways(p):
    if not p:
        return 1
    if sum(p) in forbidden:
        return 0
    count = 0
    for i, x in enumerate(p):
        if i and x == p[i - 1]:
            continue
        q = p[:i] + p[i + 1:]
        w = ways(q)
        if w:
            pred.setdefault(p, (q, x))
            count += w
    return count

no_ones = sorted(p for p in types if p[0] >= 2)
witnessed = 0
for p in no_ones:
    assert ways(p) == counts[p]
    if ways(p):
        q, reverse_order = p, []
        while q:
            q, x = pred[q]
            reverse_order.append(x)
        order = reverse_order[::-1]
        assert tuple(sorted(order)) == p
        assert forbidden.isdisjoint(accumulate(order))
        witnessed += 1
print("forbidden prefix sums:", sorted(forbidden))
print("no-one types with verified predecessor chains:", witnessed, "/", len(no_ones))

# Theorem 4.1: with one odd block r >= 3 and m even blocks,
# each connected partition contributes (-1)^(10-m) * 2^m * r.
terms = [0] * 11
for p in no_ones:
    odd = [x for x in p if x % 2]
    if len(odd) == 1:
        m = len(p) - 1
        terms[m] += (-1)**(10 - m) * 2**m * odd[0] * counts[p]
print("signed contributions for m = 0,...,10:", terms)
print("[e_(3,2^10)] X_T:", sum(terms))
print("counterexample to 4.9:", not missing and sum(terms) >= 0)
```
