```python
from collections import Counter
from itertools import combinations
import networkx as nx

def mask(xs):
    return sum(1 << x for x in xs)

def cyclic_edges(start):
    return [mask((start+i, start+(i+1) % 7)) for i in range(7)]

ring_edges = cyclic_edges(0) + cyclic_edges(7)
def ring_independent(b):
    return not any(b & e == e for e in ring_edges)

def triples(start):
    return [b for t in combinations(range(start, start+7), 3)
            if ring_independent(b := mask(t))]

S = [a | b for a in triples(0) for b in triples(7)]
assert len(S) == 49

# Exact residual facts, independent of the attachment search.
for n in (5, 6):
    edges = list(combinations(range(n), 2))
    tmask = [mask(edges.index(e) for e in combinations(t, 2))
             for t in combinations(range(n), 3)]
    survivors = Counter()
    for g in range(1 << len(edges)):
        if any(g & t == t for t in tmask):
            continue
        if any(g & t == 0 for t in tmask):
            continue
        degrees = [sum((g >> k) & 1 for k, e in enumerate(edges) if v in e)
                   for v in range(n)]
        survivors[tuple(sorted(degrees))] += 1
    print("Triangle-free labeled residuals with alpha <= 2:", n, dict(survivors))

# A ring site either has no spoke (a hole), or belongs to the block of
# sites attached to one interior vertex. Blocks are independent, of size
# at most three. Singleton blocks are implicit. For S, define its deficit
# as 6 minus the number of distinct interior vertices hit by S. Exactly
# 4 + deficit interior vertices survive. A hole in S costs one; a block
# hit k times costs max(0,k-1). Deficit >= 2 forces an independent triple.
atoms = []
triple_blocks = Counter()
for size in (1, 2, 3):
    for sites in combinations(range(14), size):
        b = mask(sites)
        if not ring_independent(b):
            continue
        hits = [(s & b).bit_count() for s in S]
        if size == 3:
            triple_blocks[max(hits)] += 1
            if max(hits) == 3:
                continue
            raise AssertionError(("unhandled triple block", sites))
        loss = mask(i for i, k in enumerate(hits) if k == (1 if size == 1 else 2))
        # An untouched double block gives a surviving vertex of residual
        # degree <= 1. It cannot belong to a five-vertex residual with alpha <= 2.
        missed_double = mask(i for i, k in enumerate(hits) if size == 2 and k == 0)
        atoms.append((b, loss, missed_double))
print("Size-three blocks by maximum simultaneous hits:", dict(triple_blocks))

weak = nx.Graph()
strong = nx.Graph()
for graph in (weak, strong):
    graph.add_nodes_from(range(len(atoms)))
for i, (b, loss, missed) in enumerate(atoms):
    for j in range(i):
        c, other_loss, other_missed = atoms[j]
        if b & c or loss & other_loss:
            continue
        weak.add_edge(i, j)
        if not ((loss & other_missed) or (other_loss & missed)):
            strong.add_edge(i, j)

# A k-clique specifies all holes and double blocks; the other sites
# have distinct private neighbors. This uses exactly 14-k interior
# vertices, so a ten-vertex completion requires k >= 4.
weak_counts = Counter({0: 1})
forced_counts = Counter()
for C in nx.enumerate_all_cliques(weak):
    weak_counts[len(C)] += 1
    if len(C) >= 4:
        losses = missed = 0
        for i in C:
            losses |= atoms[i][1]
            missed |= atoms[i][2]
        forced_counts[(losses & missed).bit_count()] += 1

strong_counts = Counter({0: 1})
first_survivor = None
for C in nx.enumerate_all_cliques(strong):
    strong_counts[len(C)] += 1
    if len(C) >= 4 and first_survivor is None:
        first_survivor = [tuple(v for v in range(14) if atoms[i][0] >> v & 1)
                          for i in C]

print("Labeled-ring footprints by k, six-vertex rejection only:", dict(sorted(weak_counts.items())))
print("Among those fitting ten vertices, number of forced rejections out of 49:",
      dict(sorted(forced_counts.items())))
print("Footprints by k after five-vertex degree rejection:", dict(sorted(strong_counts.items())))
print("First surviving footprint fitting ten vertices:", first_survivor)
```
