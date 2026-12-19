```python
from itertools import product
from collections import Counter
import networkx as nx

# Ear cell: a_i -> {b_i,c_i} -> d_i -> a_(i+1).
# Each triple (u,shift,v) is an arc of its directed distance-at-most-3 power.
layers = ((0,), (1, 2), (3,))
E = [(u, (i+j)//3, v) for i in range(3) for u in layers[i]
     for j in (1, 2, 3) for v in layers[(i+j) % 3]]
assert len(E) == 16

# If a cut is intact, every original L->R arc is in the deletion matching.
# For a heavy-arc witness, the one surviving crossing u->v is disjoint from
# all deleted crossings: none can have tail u or head v, by heaviness.
# Thus in BOTH tests it is necessary that the original crossings form a matching.
# Every L then has an L successor (4 outgoing, <=2 S, <=1 R), and every R
# has an R predecessor. Three consecutive layers cannot lack L, or lack R.
# Therefore each cell must contain both colors, even for a nonperiodic witness.
states = [x for x in product("LSR", repeat=4)
          if "L" in x and "R" in x and x.count("S") <= 2]

def transition(x, y):
    arcs = []
    for u, shift, v in E:
        if shift:
            if x[u] == "L" and y[v] == "R":
                arcs.append((u, 4+v))
        else:
            for offset, z in ((0, x), (4, y)):
                if z[u] == "L" and z[v] == "R":
                    arcs.append((offset+u, offset+v))
    return len({w for edge in arcs for w in edge}) == 2*len(arcs)

T = {x: [y for y in states if transition(x, y)] for x in states}
G0 = nx.DiGraph()
G0.add_nodes_from(x for x in states if "S" not in x)
G0.add_edges_from((x, y) for x in list(G0) for y in T[x] if "S" not in y)
bound = None
if nx.is_directed_acyclic_graph(G0):
    run = len(nx.dag_longest_path(G0))
    bound = 2*(1+run)  # <=2 S-containing cells; <=run zero-S cells per gap
    print("Maximum consecutive zero-S cells:", run,
          "; matching cuts impossible above", bound, "cells")
print("Cell states before/after pruning:", 81, len(states), flush=True)

def cut_words(n):
    def extend(path, budget):
        if len(path) == n:
            if path[0] in T[path[-1]]:
                yield path
            return
        for y in T[path[-1]]:
            if y.count("S") <= budget:
                yield from extend(path+(y,), budget-y.count("S"))
    for x in states:
        yield from extend((x,), 2-x.count("S"))

def orbit_data(p):
    edges = [(4*i+u, 4*((i+s) % p)+v)
             for i in range(p) for u, s, v in E]
    inc = [[] for _ in range(4*p)]
    out = [0]*(4*p)
    inn = [0]*(4*p)
    for j, (u, v) in enumerate(edges):
        out[u] |= 1 << j
        inn[v] |= 1 << j
        if u != v:  # an orbit looping in the quotient is not a lifted matching
            inc[min(u,v)].append((max(u,v), j))
    def match(free, F, light):
        if not free:
            yield F, light
            return
        b = free & -free
        u = b.bit_length()-1
        rest = free ^ b
        yield from match(rest, F, light)
        for v, j in inc[u]:
            if rest & (1 << v):
                a, h = edges[j]
                yield from match(rest ^ (1 << v), F | (1 << j),
                                 light | out[a] | inn[h])
    return list(match((1 << (4*p))-1, 0, 0))

matchings = {p: orbit_data(p) for p in (1, 2, 3)}
for n in range(2, max(9, min(bound or 9, 12))+1):
    words = list(cut_words(n)) if bound is None or n <= bound else []
    print("cells", n, "closed matching-cut labelings", len(words))
    for p, patterns in matchings.items():
        if n % p:
            continue
        masks = set()
        for word in words:
            hits = Counter(16*(i % p)+j for i in range(n)
                           for j, (u, s, v) in enumerate(E)
                           if word[i][u] == "L" and word[(i+s) % n][v] == "R")
            masks.add((sum(1 << j for j in hits),
                       sum(1 << j for j, count in hits.items() if count == 1)))
        all_arcs = (1 << (16*p))-1
        misses = Counter()
        disconnected = 0
        for F, light in patterns:
            heavy = all_arcs & ~light
            witnessed = 0
            for mask, singles in masks:
                surviving = mask & ~F
                if not surviving:
                    disconnected += 1
                    break
                if surviving.bit_count() == 1:
                    witnessed |= surviving & singles
            else:
                deficit = (heavy & ~witnessed).bit_count()
                misses[deficit] += 1
                if deficit == 0:
                    print("PASS: period, repeats, deleted (cell,u,shift,v):", p, n//p,
                          [(j//16, *E[j%16]) for j in range(16*p) if F >> j & 1])
                    raise SystemExit
        print("  period, repeats, matchings, intact failures, min unwitnessed, minimizers:",
              p, n//p, len(patterns), disconnected, min(misses, default=None),
              misses[min(misses)] if misses else 0, flush=True)
```
