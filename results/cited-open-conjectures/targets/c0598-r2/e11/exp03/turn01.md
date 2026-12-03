```python
from itertools import product, combinations
from collections import Counter

V = list(product(range(2), range(3), range(3), range(3)))
adj = [sum(1 << j for j, v in enumerate(V)
           if sum(a != b for a, b in zip(u, v)) == 1) for u in V]
pivots = [i for i, v in enumerate(V) if sum(v) % 3 == 0]
assert len(pivots) == 18
assert all(not (adj[i] >> j & 1) for i, j in combinations(pivots, 2))

words = "0000 0001 1001 1101 1100 1110 1112 1212".split()
S = dict(zip("ABCDEFGH", (V.index(tuple(map(int, w))) for w in words)))
pairs = list(combinations(S, 2))
print("A through H:", *words)
print("Original induced edges:", ["".join((a, b)) for a, b in pairs
                                  if adj[S[a]] >> S[b] & 1])
for p in pivots:
    flips = [a + b for a, b in pairs
             if adj[p] >> S[a] & 1 and adj[p] >> S[b] & 1]
    if flips:
        print("Pivot", V[p], "toggles", flips)

paths = ["ABCDEF", "ABCEFG", "ABCEGH"]
tests = []
for path in paths:
    vs = [S[a] for a in path]
    support = sum(1 << v for v in vs)
    rows = [(v, sum(1 << w for j, w in enumerate(vs) if abs(i-j) == 1))
            for i, v in enumerate(vs)]
    tests.append((support, rows))

counts = Counter()
for t in range(1 << len(pivots)):
    # Reflected Gray order: apply one literal local complementation per step.
    if t:
        p = pivots[(t & -t).bit_length() - 1]
        neighbors = remaining = adj[p]
        while remaining:
            bit = remaining & -remaining
            adj[bit.bit_length() - 1] ^= neighbors ^ bit
            remaining ^= bit
    passed = tuple(path for path, (support, rows) in zip(paths, tests)
                   if all((adj[v] & support) == expected for v, expected in rows))
    counts[passed] += 1

print("Exact witness partition:", dict(counts))
print("Masks without a listed induced P6:", counts[()])
assert sum(counts.values()) == 262144 and counts[()] == 0
```
