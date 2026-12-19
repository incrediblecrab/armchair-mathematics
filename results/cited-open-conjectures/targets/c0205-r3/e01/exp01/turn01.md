```python
from collections import Counter, defaultdict
from itertools import combinations, product
import numpy as np

V = range(8)
I = range(4)  # a_i = i, b_i = 4+i, with indices 0 through 3

def arc(u, v):
    return 1 << (8*u + v)

def arcs(g):
    return [(u, v) for u in V for v in V if g & arc(u, v)]

# D-S is strong iff every nonempty proper U in V-S has an arc to its
# complement W in V-S. A singleton crossing gives a witness for that arc.
cuts, labels, deletions = [], [], []
for s in range(3):
    for S in combinations(V, s):
        deletions.append(S)
        live = 255 ^ sum(1 << v for v in S)
        U = (live - 1) & live
        while U:
            W = live ^ U
            cuts.append(sum(arc(u, v) for u in V if U >> u & 1
                            for v in V if W >> v & 1))
            labels.append((S, U, W))
            U = (U - 1) & live
assert len(deletions) == 37 and len(cuts) == 2998
cuts = np.array(cuts, dtype=np.uint64)

# Enumerate labeled spanning trees and bucket by the two degree vectors.
trees = defaultdict(list)
for edges in combinations(product(I, I), 7):  # (i,j) means b_j -> a_i
    parent = list(V)
    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for i, j in edges:
        x, y = root(i), root(4+j)
        if x == y:
            break
        parent[x] = y
    else:  # seven acyclic edges on eight vertices
        da = tuple(sum(p == i for p, q in edges) for i in I)
        db = tuple(sum(q == j for p, q in edges) for j in I)
        trees[da, db].append(sum(arc(4+j, i) for i, j in edges))
ntrees = sum(map(len, trees.values()))
assert ntrees == 4096

choices = list(product(*[[j for j in I if j != i] for i in range(3)]))
cliques = sum(arc(o+i, o+j) for o in (0, 4) for i in I for j in I if i != j)
base = cliques | sum(arc(i, 4+i) for i in range(3))
compatible = strong = 0
hist = Counter()
first_hit = None

for X, Y in product(choices, repeat=2):
    # Omit a_i -> a_X[i] and b_Y[i] -> b_i for the three matched indices.
    fixed = base ^ sum(arc(i, X[i]) | arc(4+Y[i], 4+i) for i in range(3))
    da = tuple(1 + X.count(i) for i in I)
    db = tuple(1 + Y.count(j) for j in I)
    for heavy in trees[da, db]:
        compatible += 1
        g = fixed | heavy
        crossing = cuts & np.uint64(g)
        if (crossing == 0).any():
            continue
        strong += 1
        single = (crossing & (crossing - np.uint64(1))) == 0
        critical = int(np.bitwise_or.reduce(crossing[single], initial=np.uint64(0)))
        deletable = g & ~critical
        assert g.bit_count() == 28 and deletable & ~heavy == 0
        hist[deletable.bit_count()] += 1
        if not deletable and first_hit is None:
            witnesses = {e: labels[int(np.flatnonzero(crossing == arc(*e))[0])]
                         for e in arcs(g)}
            first_hit = g, witnesses

print("raw fixed-matching templates:", len(choices)**2 * ntrees)
print("degree-compatible:", compatible, "not strongly 3-connected:", compatible-strong)
print("strongly 3-connected:", strong)
print("individually deletable arcs -> number of strong templates:", sorted(hist.items()))
print("minimally strongly 3-connected:", hist[0])

if first_hit is not None:
    g, witnesses = first_hit
    E = arcs(g)
    print("arcs:", E)
    print("vertex, indegree, outdegree:",
          [(v, sum(y == v for x, y in E), sum(x == v for x, y in E)) for v in V])
    def tree(S, reverse):
        r = min(set(V) - set(S))
        seen, queue, edges = {r}, [r], []
        for u in queue:
            for v in V:
                e = (v, u) if reverse else (u, v)
                if v not in S and v not in seen and g & arc(*e):
                    seen.add(v)
                    queue.append(v)
                    edges.append(e)
        assert len(seen) == 8-len(S)
        return edges
    for S in deletions:
        print("deleted, out-tree, in-tree:", S, tree(S, False), tree(S, True))
    for e, (S, U, W) in witnesses.items():
        print("arc, separator, tail side, head side:", e, S,
              tuple(v for v in V if U >> v & 1), tuple(v for v in V if W >> v & 1))
```
