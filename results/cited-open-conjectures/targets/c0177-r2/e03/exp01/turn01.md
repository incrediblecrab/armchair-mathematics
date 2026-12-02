```python
import gzip
import json
import math
import operator
import tempfile
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path

import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

out = Path(tempfile.mkdtemp(prefix="three-port-", dir=".")).resolve()
print("Artifact directory:", out, flush=True)

# Independent coverage certificate: count labelled simple cubic graphs by
# exposing a fixed vertex and choosing neighbours by their remaining degrees.
@cache
def degree_count(state):
    if not any(state):
        return 1
    d = max(i + 1 for i, count in enumerate(state) if count)
    h = list(state)
    h[d - 1] -= 1
    total = 0
    for x in product(*(range(min(d, m) + 1) for m in h)):
        if sum(x) != d:
            continue
        nxt = tuple(h[i] - x[i] + (x[i + 1] if i < 2 else 0)
                    for i in range(3))
        total += math.prod(math.comb(m, k) for m, k in zip(h, x)) * degree_count(nxt)
    return total

all_count = {n: degree_count((0, 0, n)) for n in range(0, 15, 2)}
connected_count = {}
bases = {}
for n in range(2, 15, 2):
    target = all_count[n] - sum(
        math.comb(n - 1, k - 1) * connected_count[k] * all_count[n - k]
        for k in range(2, n, 2))
    connected_count[n] = target
    bases[n] = []
    if not target:
        continue
    buckets = {}
    mass = [0]

    def admit(edges):
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(edges)
        assert len(g) == n and all(d == 3 for _, d in g.degree())
        if not nx.is_connected(g):
            return
        a = nx.to_numpy_array(g, nodelist=range(n), dtype=np.int32)
        w = a @ a
        diagonals = []
        for _ in range(3, 11):
            w = w @ a
            diagonals.append(w.diagonal().copy())
        tags = [r.tobytes() for r in np.stack(diagonals, axis=1)]
        key = tuple(sorted(tags))
        nx.set_node_attributes(g, dict(enumerate(tags)), "walk")
        bucket = buckets.setdefault(key, [])
        match = nx.algorithms.isomorphism.categorical_node_match("walk", None)
        if any(nx.is_isomorphic(g, old, node_match=match) for old in bucket):
            return
        aut = sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(
            g, g, node_match=match).isomorphisms_iter())
        bucket.append(g)
        bases[n].append(tuple(sorted(tuple(sorted(e)) for e in g.edges())))
        mass[0] += math.factorial(n) // aut
        assert mass[0] <= target

    if n == 4:
        admit(combinations(range(4), 2))
    for e in bases.get(n - 2, []):
        for i, j in combinations(range(len(e)), 2):
            a, b = e[i]
            c, d = e[j]
            u, v = n - 2, n - 1
            admit(e[:i] + e[i+1:j] + e[j+1:] +
                  ((a,u), (b,u), (c,v), (d,v), (u,v)))
    for e in bases.get(n - 4, []):
        for i, (x, y) in enumerate(e):
            a, b, c, d = range(n - 4, n)
            admit(e[:i] + e[i+1:] +
                  ((x,a), (a,b), (a,c), (b,c), (b,d), (c,d), (d,y)))
    for k in range(4, n, 2):
        m = n - k - 2
        if m < k:
            break
        for il, left in enumerate(bases[k]):
            for right in bases[m][il if k == m else 0:]:
                shifted = tuple((a+k, b+k) for a,b in right)
                for i, (a,b) in enumerate(left):
                    for j, (c,d) in enumerate(shifted):
                        u, v = n - 2, n - 1
                        admit(left[:i] + left[i+1:] + shifted[:j] + shifted[j+1:] +
                              ((a,u), (b,u), (c,v), (d,v), (u,v)))

    # Fill any gap by degree-preserving switches. Stop only at the exact
    # labelled count, not on the assumption that the augmentations suffice.
    pos = 0
    while mass[0] < target and pos < len(bases[n]):
        e = bases[n][pos]
        pos += 1
        eset = set(e)
        for i, j in combinations(range(len(e)), 2):
            a,b = e[i]
            c,d = e[j]
            if len({a,b,c,d}) != 4:
                continue
            for x,y in ((c,d), (d,c)):
                f, h = tuple(sorted((a,x))), tuple(sorted((b,y)))
                if f not in eset and h not in eset:
                    admit(e[:i] + e[i+1:j] + e[j+1:] + (f,h))
            if mass[0] == target:
                break
    assert mass[0] == target, (n, mass[0], target)
    print("order, nonisomorphic bases, verified labelled mass:",
          n, len(bases[n]), target, flush=True)

rim = [(i,(i+1)%16) for i in range(16)] + [
    (0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)]
rows = ["13524","02345","01345","01425","01235","01234"]
pent = [(5*i+k, 5*i+(k+1)%5) for i in range(6) for k in range(5)]
pent += [(5*i+k, 5*int(j)+rows[int(j)].index(str(i)))
         for i,row in enumerate(rows) for k,j in enumerate(row) if i < int(j)]
catalogue = [(n,e) for n,graphs in bases.items() for e in graphs] + [(16,rim),(30,pent)]
with gzip.open(out/"bases.json.gz", "wt") as f:
    json.dump(catalogue, f, separators=(",",":"))

# First sufficient interface family: all ports independent-coloured, and B
# absent within distance one of every port. Complementary port triples then
# fit: the cross-cut minima for A and B are at least 3 and 5 respectively.
s = (1,1,2,3)
all_masks = []
for n, group in __import__("itertools").groupby(catalogue, operator.itemgetter(0)):
    hist = Counter()
    for _, edges in group:
        base = nx.Graph()
        base.add_nodes_from(range(n))
        base.add_edges_from(edges)
        assert nx.is_connected(base) and all(d == 3 for _,d in base.degree())
        masks = []
        for root in range(n):
            ports = sorted(base[root])
            g = base.copy()
            g.remove_node(root)
            if not nx.is_connected(g):
                masks.append(-1)
                hist[-1] += 1
                continue
            D = dict(nx.all_pairs_shortest_path_length(g))
            def lit(v,c):
                return 4*v+c+1
            clauses = []
            for v in g:
                clauses.append([lit(v,c) for c in range(4)])
                clauses.extend([-lit(v,a),-lit(v,b)] for a,b in combinations(range(4),2))
            for u,v in combinations(g,2):
                clauses.extend([-lit(u,c),-lit(v,c)] for c in range(4) if D[u][v] <= s[c])
            clauses.extend([-lit(v,3)] for v in g if min(D[p][v] for p in ports) <= 1)
            mask = 0
            with Minisat22(bootstrap_with=clauses) as solver:
                for t in range(4):
                    colors = (0,t//2,t%2)
                    if solver.solve(assumptions=[lit(p,c) for p,c in zip(ports,colors)]):
                        positive = {x for x in solver.get_model() if x > 0}
                        col = {v:next(c for c in range(4) if lit(v,c) in positive) for v in g}
                        assert tuple(col[p] for p in ports) == colors
                        assert all(col[u] != col[v] or D[u][v] > s[col[u]]
                                   for u,v in combinations(g,2))
                        assert all(D[p][v] >= 2 for p in ports for v in g if col[v] == 3)
                        mask |= 1 << t
            masks.append(mask)
            hist[mask] += 1
        all_masks.append(masks)
    print("order, deleted-root mask histogram (-1 disconnected, 0 needs other profiles):",
          n, dict(sorted(hist.items())), flush=True)
with gzip.open(out/"masks.json.gz", "wt") as f:
    json.dump(all_masks, f, separators=(",",":"))
```
