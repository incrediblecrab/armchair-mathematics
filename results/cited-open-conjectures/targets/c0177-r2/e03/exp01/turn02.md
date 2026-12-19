```python
import gzip
import json
from collections import Counter
from itertools import combinations, groupby, product
from pathlib import Path
from time import monotonic

import networkx as nx
from pysat.solvers import Minisat22

out = Path("three-port-5y4kuwos")
with gzip.open(out / "bases.json.gz", "rt") as f:
    catalogue = json.load(f)
with gzip.open(out / "masks.json.gz", "rt") as f:
    old_masks = json.load(f)

s = (1, 1, 2, 3)
patterns = [t for t in product(range(4), repeat=3)
            if t <= tuple(1-c if c < 2 else c for c in t)]
assert len(patterns) == 36
pairs = ((0, 1), (0, 2), (1, 2))
start = monotonic()

for n, items in groupby(enumerate(catalogue), lambda x: x[1][0]):
    totals = Counter()
    dest = out / f"witness-{n}.jsonl.gz"
    with gzip.open(dest, "wt", compresslevel=3) as f:
        for idx, (_, edges) in items:
            base = nx.Graph()
            base.add_nodes_from(range(n))
            base.add_edges_from(edges)
            for root in range(n):
                if old_masks[idx][root] == -1:
                    continue
                g = base.copy()
                ports = sorted(g[root])
                g.remove_node(root)
                assert nx.is_connected(g)
                vs = sorted(g)
                D = dict(nx.all_pairs_shortest_path_length(g))
                adj = sum(int(D[ports[i]][ports[j]] == 1) << k
                          for k, (i, j) in enumerate(pairs))
                def lit(v, c):
                    return 4*v + c + 1
                clauses = []
                for v in vs:
                    clauses.append([lit(v,c) for c in range(4)])
                    clauses.extend([-lit(v,c), -lit(v,k)] for c,k in combinations(range(4),2))
                for u,v in combinations(vs,2):
                    clauses.extend([-lit(u,c), -lit(v,c)] for c in range(4) if D[u][v] <= s[c])
                near = {(p,c,r): frozenset(-lit(v,c) for v in vs
                                            if v not in ports and D[p][v] < r)
                        for p in ports for c in (2,3) for r in range(s[c]+1)}
                layers = [[sum(1 << v for v in vs if D[p][v] == r) for r in range(3)]
                          for p in ports]
                found = {}
                def record(model, t):
                    verts = [[], [], [], []]
                    colors = {}
                    for x in model:
                        if x > 0:
                            v,c = divmod(x-1,4)
                            if v != root:
                                verts[c].append(v)
                                colors[v] = c
                    assert len(colors) == len(vs) and sum(map(len,verts)) == len(vs)
                    assert tuple(colors[p] for p in ports) == t
                    assert all(D[a][b] > s[c] for c in range(4)
                               for a,b in combinations(verts[c],2))
                    A,B = (sum(1 << v for v in verts[c]) for c in (2,3))
                    symbols = []
                    for i,(l0,l1,l2) in enumerate(layers):
                        a = 0 if A & l0 else 1 if A & l1 else 2
                        b = 0 if B & l0 else 1 if B & l1 else 2 if B & l2 else 3
                        symbols.append(12*t[i] + 4*a + b)
                    code = sum(z << (6*i) for i,z in enumerate(symbols))
                    if code not in found:
                        found[code] = sum(c << (2*v) for v,c in colors.items())
                    return tuple(symbols)
                with Minisat22(bootstrap_with=clauses) as solver:
                    for t in patterns:
                        ass = [lit(p,c) for p,c in zip(ports,t)]
                        if not solver.solve(assumptions=ass):
                            continue
                        syms = record(solver.get_model(), t)
                        targets = {c: [min([s[c]] + [D[p][q] for q,k in zip(ports,t) if k == c])
                                       for p in ports] for c in (2,3)}
                        optimum = tuple(12*t[i] + 4*targets[2][i] + targets[3][i]
                                        for i in range(3))
                        if syms == optimum:
                            continue
                        extra = {c: set().union(*(near[p,c,r] for p,r in zip(ports,targets[c])))
                                 for c in (2,3)}
                        both = extra[2] | extra[3]
                        if solver.solve(assumptions=ass+sorted(both)):
                            assert record(solver.get_model(),t) == optimum
                        elif extra[2] and extra[3]:
                            for c in (2,3):
                                if solver.solve(assumptions=ass+sorted(extra[c])):
                                    record(solver.get_model(),t)
                totals["lobes"] += 1
                totals["witnesses"] += len(found)
                totals["empty"] += not found
                print(json.dumps([idx,root,adj,sorted(found.items())],separators=(",",":")),file=f)
    print(n, dict(totals), "elapsed seconds", round(monotonic()-start,1), flush=True)
```
