```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

P = list(combinations(range(1, 6), 2))
idx = {p: i for i, p in enumerate(P)}
links = [(i, j) for i, j in combinations(range(10), 2) if set(P[i]).isdisjoint(P[j])]
N = [sorted(j if i == v else i for i, j in links if v in (i, j)) for v in range(10)]
assert len(links) == 15 and all(len(n) == 3 for n in N)

actions = [[idx[tuple(sorted((p[a-1], p[b-1])))] for a, b in P]
           for p in permutations(range(1, 6))]
seen, orbits = set(), []
for mask in range(1, 1024):
    if mask in seen:
        continue
    S = [v for v in range(10) if mask >> v & 1]
    orbit = {sum(1 << action[v] for v in S) for action in actions}
    assert mask == min(orbit) and seen.isdisjoint(orbit)
    seen.update(orbit)
    orbits.append((mask, S, len(orbit)))
assert seen == set(range(1, 1024)) and len(orbits) == 33

def instance(S):
    def port(v, w):
        return 5*v + 2 + N[v].index(w) if v in S else 5*v
    E = [(port(v, w), port(w, v)) for v, w in links]
    for v in S:
        E.extend((5*v+h, 5*v+2+r) for h in range(2) for r in range(3))
    G = nx.Graph(E)
    assert len(G) == 10+4*len(S) and G.number_of_edges() == len(E) == 15+6*len(S)
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    return G, E

def solve(E):
    m = len(E)
    L = nx.Graph()
    L.add_nodes_from(range(m))
    L.add_edges_from((i, j) for i, j in combinations(range(m), 2)
                     if not set(E[i]).isdisjoint(E[j]))
    def x(i, c):
        return 6*i+c+1
    cnf = []
    for i in range(m):
        row = [x(i, c) for c in range(6)]
        cnf.append(row)
        cnf.extend([-a, -b] for a, b in combinations(row, 2))
        for j, d in nx.single_source_shortest_path_length(L, i, cutoff=2).items():
            if j > i:
                cnf.extend([-x(i, c), -x(j, c)] for c in range(0 if d == 1 else 2, 6))
    with Minisat22(bootstrap_with=cnf) as sat:
        if not sat.solve():
            return None
        pos = {z for z in sat.get_model() if z > 0}
    C = []
    for i in range(m):
        chosen = [c for c in range(6) if x(i, c) in pos]
        assert len(chosen) == 1
        C.append(chosen[0])
    return C

def verify(G, E, C):
    assert len(E) == len(C) and set(C) <= set(range(6))
    for c in range(6):
        F = {frozenset(e) for e, a in zip(E, C) if a == c}
        ends = {v for e in F for v in e}
        assert len(ends) == 2*len(F)
        if c >= 2:
            assert {frozenset(e) for e in G.subgraph(ends).edges()} == F

checked, placements, candidates = Counter(), Counter(), []
print("mask(hex) orbit-size : link colors / internal colors for each selected vertex")
for mask, S, size in orbits:
    G, E = instance(S)
    C = solve(E)
    if C is None:
        candidates.append(mask)
        print(f"{mask:03x} {size} UNSAT (requires proof check)", flush=True)
        continue
    verify(G, E, C)
    checked[len(S)] += 1
    placements[len(S)] += size
    blocks = [C[15+6*i:21+6*i] for i in range(len(S))]
    print(f"{mask:03x} {size} :", "/".join("".join(map(str, part))
                                            for part in [C[:15], *blocks]), flush=True)
    if mask == 1023:
        palettes = [set(b) & {2, 3, 4, 5} for b in blocks]
        forbidden = [len(palettes[v] | palettes[w]) for v, w in links]
        print("Full substitution witness: internal strong-color count histogram",
              dict(sorted(Counter(map(len, palettes)).items())),
              "; joins by (# strong colors forbidden by their two blocks, ordinary/strong chosen)",
              dict(sorted(Counter((a, "ordinary" if c < 2 else "strong")
                                  for a, c in zip(forbidden, C[:15])).items())))
print("Verified orbits by |S|:", [checked[k] for k in range(1, 11)])
print("Covered labeled placements by |S|:", [placements[k] for k in range(1, 11)])
print("Totals:", sum(checked.values()), "verified orbits;", sum(placements.values()),
      "covered placements; unchecked UNSAT candidates:", [f"{m:03x}" for m in candidates])
```
