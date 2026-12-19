```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

V = range(14)  # a_i = i, b_i = 7+i
E = ([(i, (i+1) % 7) for i in range(7)] +
     [(7+i, 7+(i+2) % 7) for i in range(7)] +
     [(i, 7+i) for i in range(7)])
names = [f"{s}{i}" for s in ("A", "B", "S") for i in range(7)]
seed = nx.Graph()
seed.add_nodes_from(V)
seed.add_edges_from(E)
assert len(seed.edges) == 21 and max(nx.triangles(seed).values()) == 0
subsets = np.arange(1 << 14, dtype=np.int32)

def scale(values):
    q = [Fraction(float(x)).limit_denominator(100000) for x in values]
    assert min(q) >= 0 and sum(q) == 1
    d = lcm(*(x.denominator for x in q))
    return [int(x*d) for x in q]

def certify(G):
    masks = sorted(sum(1 << v for v in clique)
                   for clique in nx.find_cliques(nx.complement(G)))
    A = np.array([[(m >> v) & 1 for v in V] for m in masks])
    lp = linprog([0]*14 + [1],
                 A_ub=np.column_stack((A, -np.ones(len(A)))),
                 b_ub=np.zeros(len(A)), A_eq=[[1]*14 + [0]], b_eq=[1],
                 bounds=(0, None), method="highs-ds")
    assert lp.success, lp.message
    w = scale(lp.x[:14])
    p = scale(-lp.ineqlin.marginals)
    support = [(m, z) for m, z in zip(masks, p) if z]

    # Independent exhaustive check, starting from edges, not the clique list.
    independent = np.ones(1 << 14, dtype=bool)
    for u, v in G.edges:
        e = (1 << u) | (1 << v)
        independent &= (subsets & e) != e
    maximal = independent.copy()
    for v in V:
        maximal &= ~(((subsets & (1 << v)) == 0) & independent[subsets | (1 << v)])
    assert masks == np.flatnonzero(maximal).tolist()
    inds = np.flatnonzero(independent).tolist()
    maxw = max(sum(w[v] for v in V if m & (1 << v)) for m in inds)
    cover = [sum(z for m, z in support if m & (1 << v)) for v in V]
    t = Fraction(maxw, sum(w))
    # These opposite exact bounds certify optimality without trusting LP tolerances.
    assert t == Fraction(min(cover), sum(p))
    return dict(t=t, alpha=max(m.bit_count() for m in inds), mis=len(masks),
                w=w, maxw=maxw, support=support, cover=cover)

print("A_i=outer edge i->i+1, B_i=inner edge i->i+2, S_i=spoke i.")
s = certify(seed)
print("Seed: planar, alpha, optimal t =",
      nx.check_planarity(seed)[0], s["alpha"], str(s["t"]))

planar = set()
buckets = defaultdict(list)
classes = []
for k in range(5):
    nplanar = nminimal = 0
    for D in combinations(range(21), k):
        d = sum(1 << j for j in D)
        if any((d ^ (1 << j)) in planar for j in D):
            planar.add(d)
            nplanar += 1
            continue
        H = seed.copy()
        H.remove_edges_from(E[j] for j in D)
        ok, emb = nx.check_planarity(H)
        if not ok:
            continue
        emb.check_structure()
        planar.add(d)
        nplanar += 1
        nminimal += 1
        bucket = buckets[k, nx.weisfeiler_lehman_graph_hash(H)]
        for r in bucket:
            if nx.is_isomorphic(H, r["graph"]):
                r["multiplicity"] += 1
                break
        else:
            r = dict(graph=H, D=tuple(names[j] for j in D), multiplicity=1,
                     rotation=[list(emb.neighbors_cw_order(v)) for v in V],
                     **certify(H))
            bucket.append(r)
            classes.append(r)

    layer = [r for r in classes if len(r["D"]) == k]
    assert sum(r["multiplicity"] for r in layer) == nminimal
    hist = Counter(r["t"] for r in layer)
    print(f"k={k}: tested={comb(21,k)}, planar={nplanar}, "
          f"minimal={nminimal}, isomorphism_classes={len(layer)}")
    for t, count in sorted(hist.items()):
        group = [r for r in layer if r["t"] == t]
        print("  t=", str(t), "classes=", count,
              "labelled=", sum(r["multiplicity"] for r in group),
              "alpha values=", sorted({r["alpha"] for r in group}))

assert classes
best = min(classes, key=lambda r: (r["t"], len(r["support"]), r["D"]))
hits = [r for r in classes if r["t"] < Fraction(3, 8)]
print("Total hit classes:", len(hits))
for r in hits or [best]:
    print("Deleted:", r["D"], "alpha:", r["alpha"], "maximal sets:", r["mis"],
          "t:", str(r["t"]), "chi_f:", str(1/r["t"]))
    print("Clockwise neighbors, in vertex order 0..13:", r["rotation"])
    print("Integer weights:", r["w"], "total:", sum(r["w"]),
          "maximum independent weight:", r["maxw"])
    print("Distribution (subset bitmask, multiplicity):", r["support"])
    print("Vertex inclusion counts:", r["cover"],
          "out of", sum(z for _, z in r["support"]))
```
