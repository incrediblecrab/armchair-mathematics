```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
import networkx as nx

def maximal_stable_masks(G):
    return [sum(1 << x for x in I) for I in nx.find_cliques(nx.complement(G))]

def stats(counts):
    total = sum(counts.values())
    return dict(sorted(counts.items())), Fraction(sum(k*v for k,v in counts.items()), total)

# Enumerate labeled simple b-regular hosts, not unions of b random matchings.
C = nx.cycle_graph(5)
Is = maximal_stable_masks(C)
pairs = [tuple(i for i in range(5) if s >> i & 1) for s in Is]
for b in range(1, 6):
    rows = [sum(1 << i for i in comb) for comb in combinations(range(5), b)]
    counts = Counter()
    best = [26, None]
    def search(prefix, degrees):
        if len(prefix) == 5:
            k = max((prefix[i] & J).bit_count() + (prefix[j] & J).bit_count()
                    for i,j in pairs for J in Is)
            counts[k] += 1
            if k < best[0]:
                best[:] = k, tuple(prefix)
            return
        for row in rows:
            nxt = tuple(v + ((row >> j) & 1) for j,v in enumerate(degrees))
            if all(x <= b <= x + 4 - len(prefix) for x in nxt):
                search(prefix + [row], nxt)
    search([], (0,)*5)
    print("C5", b, "distribution, mean", stats(counts), "minimizer row masks", best)

# At b=1 every host is a bijection. Petersen is vertex-transitive, so fixing
# the first image to zero and multiplying multiplicities by ten is exact.
P = nx.petersen_graph()
A = maximal_stable_masks(P)
subsets = {k: [t for t in combinations(range(10), k)
               if all(not P.has_edge(i,j) for i,j in combinations(t,2))]
           for k in (3,4)}
valid = {k: {sum(1 << u for u in t) for t in subsets[k]} for k in (3,4)}
counts = Counter()
examples = {}
for rest in permutations(range(1,10)):
    p = (0,) + rest
    bits = tuple(1 << u for u in p)
    if any((bits[i]|bits[j]|bits[k]|bits[l]) in valid[4] for i,j,k,l in subsets[4]):
        score = 4
    elif any((bits[i]|bits[j]|bits[k]) in valid[3] for i,j,k in subsets[3]):
        score = 3
    else:
        # The union has degree at most six on ten vertices.
        score = 2
    counts[score] += 10
    examples.setdefault(score, p)
assert sum(counts.values()) == factorial(10) and max(s.bit_count() for s in A) == 4
print("Petersen", 1, "distribution, mean", stats(counts), "minimizer", examples[min(counts)])
```
