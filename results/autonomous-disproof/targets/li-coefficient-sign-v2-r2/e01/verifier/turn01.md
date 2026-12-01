```python
from collections import Counter, defaultdict
from math import comb, factorial, prod

G = defaultdict(set)
for i, length in enumerate((15, 12, 2, 1), 1):
    u = "h"
    for j in range(1, length + 1):
        v = (i, j)
        G[u].add(v)
        G[v].add(u)
        u = v

n = len(G)
edges = sum(map(len, G.values())) // 2
delta = max(map(len, G.values()))
print("n, edges, maximum degree:", n, edges, delta)
for u in G:
    if len(G[u]) == delta:
        print("maximum-degree vertex and its adjacent leaves:", u,
              sorted(v for v in G[u] if len(G[v]) == 1))

arms = []
for v in sorted(G["h"]):
    prev, length = "h", 1
    while G[v] - {prev}:
        w, = G[v] - {prev}
        prev, v = v, w
        length += 1
    arms.append(length)
assert edges == n - 1 == sum(arms)

def partitions(s, least=1):
    if s == 0:
        yield ()
    for first in range(least, s + 1):
        for rest in partitions(s - first, first):
            yield (first,) + rest

# On each arm, the hub block occupies a prefix. The remaining suffix
# is cut into intervals; every distinct ordering of their sizes is one cut.
outside = Counter({(): 1})
for length in arms:
    arm = []
    for s in range(length + 1):
        for parts in partitions(s):
            ways = factorial(len(parts)) // prod(
                factorial(m) for m in Counter(parts).values())
            arm.append((parts, ways))
    combined = Counter()
    for a, x in outside.items():
        for b, y in arm:
            combined[tuple(sorted(a + b))] += x * y
    outside = combined

counts = Counter()
for parts, ways in outside.items():
    hub_size = n - sum(parts)
    counts[tuple(sorted(parts + (hub_size,)))] += ways

expected = set(partitions(n))
missing = expected - counts.keys()
print("expected types, realized types, missing types:",
      len(expected), len(counts), len(missing))
if missing:
    print("first missing type:", min(missing))
by_cuts = Counter()
for parts, ways in counts.items():
    by_cuts[len(parts) - 1] += ways
assert all(by_cuts[j] == comb(edges, j) for j in range(edges + 1))
print("total cuts counted:", sum(counts.values()))

k, rem = divmod(n - 3, 2)
assert rem == 0
A = [0] * (k + 1)
for parts, ways in counts.items():
    odd = [q for q in parts if q % 2]
    if len(odd) == 1 and odd[0] >= 3:
        A[len(parts) - 1] += odd[0] * ways

# Each even row ends in a 2. In the odd row q = 3 + 2i the
# 3 ends the row once, and a 2 ends it in the other i placements.
terms = [(-1)**(k-r) * 2**r * a for r, a in enumerate(A)]
print("A:", A)
print("positive subtotal, negative subtotal, coefficient:",
      sum(t for t in terms if t > 0),
      sum(t for t in terms if t < 0), sum(terms))
```
