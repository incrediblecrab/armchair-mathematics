```python
from collections import Counter
from itertools import combinations, permutations, product
import networkx as nx
from pysat.solvers import Minisat22

def belt(a, b):
    return [(a[i], a[(i+1)%5], b[i]) for i in range(5)] + [
        (a[i], b[(i-1)%5], b[i]) for i in range(5)]

a, b, d = [tuple(range(s, s+5)) for s in (1, 6, 11)]
seed = [(0, a[i], a[(i+1)%5]) for i in range(5)] + belt(a, b)
layer = belt(b, d)
sphere = seed + [(11, b[i], b[(i+1)%5]) for i in range(5)]

def edges(faces):
    return {tuple(sorted(e)) for f in faces for e in combinations(f, 2)}

parent = nx.Graph(list(edges(sphere)))
assert nx.check_planarity(parent)[0] and nx.node_connectivity(parent) == 5
assert parent.degree(0) == parent.degree(11) == 5
assert nx.shortest_path_length(parent, 0, 11) == 3
assert len(parent.edges) == 3*len(parent)-6
print("Certified parent: icosahedron; seed deletes 11; layer deletes 0,11.",
      "Alignment preserves indices modulo 5.", flush=True)

def mark_options(faces, rim):
    opts = {}
    for mask in [-1, *range(32)]:
        protected = {rim[i] for i in range(5) if mask >= 0 and mask & (1<<i)}
        marks = tuple(f for f in faces if mask >= 0 and protected.isdisjoint(f))
        opts.setdefault(marks, mask)
    return list(opts.items())

S, L = mark_options(seed, b), mark_options(layer, d)
cap = [(d[0], d[1], 16), (d[1], d[2], 16),
       (d[2], d[3], 17), (d[3], d[4], 17)]
remaining = list(permutations((0, 1, 3), 2))
tip_pairs = list(product(range(4), repeat=2))

def run(sm, lm):
    faces = [list(seed), list(layer), cap]
    n = 18
    for side, marks in enumerate((sm, lm)):
        for f in marks:
            faces[side].remove(f)
            u, v, w = f
            faces[side].extend([(n,u,v), (n,v,w), (n,w,u)])
            n += 1
    sides = [nx.Graph(list(edges(ff))) for ff in faces]
    G = nx.compose_all(sides)
    assert set(G) == set(range(n)) and min(dict(G.degree()).values()) >= 3
    cnf = []
    def col(v, c):
        return 4*v+c+1
    for v in range(n):
        xs = [col(v,c) for c in range(4)]
        cnf.append(xs)
        cnf.extend([-x,-y] for x,y in combinations(xs,2))

    # Each side exports the exact four membership bits of its open-neighbor
    # color set. Both sides refer to the same five rim color variables.
    top = 4*n
    def side_bits(H, v):
        nonlocal top
        bits = []
        for c in range(4):
            top += 1
            q = top
            xs = [col(w,c) for w in H[v]]
            cnf.append([-q, *xs])
            cnf.extend([-x,q] for x in xs)
            bits.append(q)
        return bits

    for v in range(n):
        if v in b or v in d:
            hs = [H for H in sides if v in H]
            assert len(hs) == 2
            left, right = (side_bits(H,v) for H in hs)
            for x,y in combinations(range(4),2):
                cnf.append([left[x],right[x],left[y],right[y]])
        else:
            for x,y in combinations(range(4),2):
                cnf.append([col(w,c) for w in G[v] for c in (x,y)])
    # Seeing >=3 colors means no two colors are both absent.
    # Pinning the first rainbow triple removes precisely a factor of 24.
    cnf.extend([[col(d[i],i)] for i in range(3)])
    counts = []
    witness = None
    with Minisat22(bootstrap_with=cnf) as solver:
        for x,y in remaining:
            fixed = [col(d[3],x), col(d[4],y)]
            k = 0
            for u,v in tip_pairs:
                if solver.solve(assumptions=fixed+[col(16,u),col(17,v)]):
                    k += 1
                    if witness is None:
                        model = set(solver.get_model())
                        colors = [next(c for c in range(4) if col(z,c) in model)
                                  for z in range(n)]
                        assert all(len({colors[w] for w in G[z]}) >= min(3,G.degree(z))
                                   for z in G)
                        witness = ''.join(map(str, colors))
            counts.append(k)
    return counts, witness

tuple_hist, pair_hist = Counter(), Counter()
worst = None
for sm, s in S:
    for lm, l in L:
        counts, witness = run(sm,lm)
        nr = 24*sum(k > 0 for k in counts)
        np = 24*sum(counts)
        tuple_hist[nr] += 1
        pair_hist[np] += 1
        key = (nr,np,s,l)
        if worst is None or key < worst[0]:
            worst = (key, counts, witness)
print("distinct seed/layer mark choices:", len(S), len(L))
print("labeled surviving rim tuple count -> cases:", sorted(tuple_hist.items()))
print("labeled (rim tuple, tip pair) count -> cases:", sorted(pair_hist.items()))
print("minimum (tuples, joint assignments, seed mask, layer mask),",
      "tip-pair counts for suffixes", remaining, "and one full witness:", worst)
print("Mask -1 means no marks; otherwise stellate all listed pre-cap faces",
      "disjoint from the indicated outgoing rim subset. Center labels start",
      "at 18, in seed then layer face-list order.")
```
