```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

# Four triangles attain the smallest possible total odd-cycle length, 12.
# Up to permuting colors and triangles, only the multiplicities of their
# missing colors matter: every permutation of a triangle is dihedral.
C = range(4)
def partial_matchings(vertices):
    if not vertices:
        yield ()
        return
    a, *rest = vertices
    yield from partial_matchings(rest)
    for k, b in enumerate(rest):
        for p in partial_matchings(rest[:k] + rest[k+1:]):
            yield ((a, b),) + p

for missing in combinations_with_replacement(C, 4):
    freq = [missing.count(c) for c in C]
    if freq != sorted(freq, reverse=True):
        continue
    words = [tuple(c for c in C if c != m) for m in missing]
    gaps = [[frozenset(((i, w[j]), (i, w[(j+1) % 3]))) for j in range(3)]
            for i, w in enumerate(words)]
    choices = list(product(*gaps))
    full = (1 << len(choices)) - 1
    layers = [list(partial_matchings([(i, c) for i in C if c in words[i]]))
              for c in C]
    killed = {}
    for layer in layers:
        for matching in layer:
            for a, b in matching:
                i, j = a[0], b[0]
                killed[a, b] = sum(1 << t for t, edges in enumerate(choices)
                                    if missing[i] == missing[j]
                                    and a in edges[i] and b in edges[j])
    valid = 0
    failed = Counter()
    example = {}
    for parts in product(*layers):
        pairing = sum(parts, ())
        cycle_pairs = [(a[0], b[0]) for a, b in pairing]
        if len(set(cycle_pairs)) != len(pairing):
            continue  # Exactly the alternating-square exclusion for triangles.
        valid += 1
        blocked = 0
        for link in pairing:
            blocked |= killed[link]
        if blocked == full:
            failed[len(pairing)] += 1
            example.setdefault(len(pairing), pairing)
    print("missing:", missing, "square-free pairings:", valid,
          "no transversal by link count:", dict(sorted(failed.items())))
    for k in sorted(example):
        print("  representative:", words, example[k])

# For the later lengths, compute exactly the minimum number of DISTINCT
# eligible gap edges in one odd word. Closed walks on adjacent-unequal
# triples generate exactly the cyclic words, including wraparound windows.
states = [(a,b,c) for a,b,c in product(C, repeat=3) if a != b and b != c]
N = len(states)
W = np.full((N,N), 1000, dtype=np.int32)
for i,(a,b,c) in enumerate(states):
    for d in C:
        if c != d:
            W[i,states.index((b,c,d))] = int(len({a,b,c,d}) < 4)
D = np.full((N,N), 1000, dtype=np.int32)
np.fill_diagonal(D, 0)
by_minimum = {}
for n in range(1, 62):  # 61 + 3 + 3 + 3 = 70
    D = (D[:,:,None] + W[None,:,:]).min(axis=1)
    if n >= 3 and n % 2:
        by_minimum.setdefault(int(D.diagonal().min()), []).append(n)
print("minimum eligible edges -> odd lengths:", by_minimum)
```
