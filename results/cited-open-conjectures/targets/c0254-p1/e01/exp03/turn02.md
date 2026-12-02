```python
from collections import Counter
from itertools import combinations, permutations, product

# Reduce all labeled punctures and port permutations to their balanced
# boundary-color tables. This time test validity by forbidding monochromatic P3s.
V = list(combinations(range(5), 2))
E = [(u, v) for u, v in combinations(range(10), 2) if not set(V[u]) & set(V[v])]
cuts = [(e, f) for e, f in combinations(E, 2) if not set(e) & set(f)]
odd = {b for b in range(16) if b.bit_count() % 2}
split = [1 | (1 << k) for k in (1, 2, 3)]
allowed = [odd | {s, 15 ^ s} for s in split]
table_types = Counter()
for cut in cuts:
    adj = [set() for _ in V]
    for u, v in E:
        if (u, v) not in cut:
            adj[u].add(v)
            adj[v].add(u)
    triples = {(1 << v) | (1 << u) | (1 << w)
               for v in range(10) for u, w in combinations(adj[v], 2)}
    balanced = [m for m in range(1024)
                if m.bit_count() == 5 and all((m & t) not in (0, t) for t in triples)]
    ends = cut[0] + cut[1]
    for perm in permutations(range(4)):
        colors = {sum(((m >> ends[p]) & 1) << j for j, p in enumerate(perm))
                  for m in balanced}
        s = sum(1 << j for j, p in enumerate(perm) if p < 2)
        assert colors == odd | {s, 15 ^ s}
        table_types[allowed.index(colors)] += 1
print("exact balanced port-color supports:", [sorted(a) for a in allowed])
print("cut/permutation counts for each:", sorted(table_types.items()))

# For a bichromatic link orient it from its black port to its white port.
# Enumerate all ten link directions, then all 3^5 possible local table choices.
edges = list(combinations(range(5), 2))
nbr = [[j for j in range(5) if i != j] for i in range(5)]
good = [[0] * 3 for _ in range(5)]
one_even = Counter()
for h in range(1 << 10):
    words = [0] * 5
    for k, (u, v) in enumerate(edges):
        if (h >> k) & 1:
            u, v = v, u
        words[u] |= 1 << nbr[u].index(v)
    even = [v for v in range(5) if words[v] not in odd]
    if len(even) == 1 and words[even[0]].bit_count() == 2:
        one_even[even[0], words[even[0]]] += 1
    for v, w in enumerate(words):
        for t, a in enumerate(allowed):
            if w in a:
                good[v][t] |= 1 << h

hist = Counter()
for types in product(range(3), repeat=5):
    common = (1 << 1024) - 1
    for v, t in enumerate(types):
        common &= good[v][t]
    hist[common.bit_count()] += 1
print("valid orientations -> number of five-block table choices:", sorted(hist.items()))
print("fixed sole even vertex and fixed two outgoing links:",
      "number of such prescriptions:", len(one_even),
      "extensions per prescription:", sorted(set(one_even.values())))
assert sum(hist.values()) == 243 and min(hist) > 0
assert len(one_even) == 30 and set(one_even.values()) == {8}
```
