```python
from itertools import combinations, product
from pathlib import Path
from importlib.metadata import distributions
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def canonical(G):
    def search(part):
        while True:
            new = []
            for cell in part:
                groups = {}
                for v in cell:
                    key = tuple(len(set(G[v]).intersection(C)) for C in part)
                    groups.setdefault(key, []).append(v)
                new.extend(groups[k] for k in sorted(groups))
            if len(new) == len(part):
                break
            part = new
        for i, cell in enumerate(part):
            if len(cell) > 1:
                return min(search(part[:i] + [[v], [u for u in cell if u != v]] + part[i+1:])
                           for v in cell)
        lab = {C[0]: i for i, C in enumerate(part)}
        return tuple(sorted(tuple(sorted((lab[a], lab[b]))) for a,b in G.edges()))
    return nx.Graph(search([list(G)]))

def encode(G, j, h):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    k = j+h
    var = lambda e,c: 1+k*E.index(tuple(sorted(e)))+c
    clauses = []
    for e in E:
        row = [var(e,c) for c in range(k)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in combinations(row,2))
    for e,f in combinations(E,2):
        adjacent = bool(set(e)&set(f))
        close = adjacent or any(G.has_edge(a,b) for a in e for b in f)
        if close:
            clauses.extend([-var(e,c),-var(f,c)] for c in range(0 if adjacent else j,k))
    return E,var,clauses

def representative(t,j):
    maps = [{},{}]
    out = []
    for c in t:
        m = maps[int(c>=j)]
        if c not in m:
            m[c] = (j if c>=j else 0)+len(m)
        out.append(m[c])
    return tuple(out)

def table(G,P,j,h):
    E,var,C = encode(G,j,h)
    reps = sorted({representative(t,j) for t in product(range(j+h),repeat=4)})
    ok = set()
    with Solver(name='g4', bootstrap_with=C) as s:
        for t in reps:
            if s.solve(assumptions=[var(e,c) for e,c in zip(P,t)]):
                ok.add(t)
    return reps,ok

for g6 in (b'QgAQpW_CC?`??H?G?A??Q?@W?Ao', b'QgAQpW_C??o@?H?G?A??QA?W?Ao'):
    G = canonical(nx.from_graph6_bytes(g6))
    u,v = min(tuple(sorted(e)) for e in G.edges())
    p = sorted(set(G[u])-{v}) + sorted(set(G[v])-{u})
    B = G.copy()
    B.remove_nodes_from([u,v])
    pendant = [(a,18+i) for i,a in enumerate(p)]
    B.add_edges_from(pendant)
    print("B",g6.decode(),"canonical edges",sorted(tuple(sorted(e)) for e in G.edges()),
          "cut", (u,v), "ports", p, flush=True)
    for j,h in ((2,4),(1,7)):
        reps,ok = table(B,pendant,j,h)
        print((j,h),"orbits",len(ok),"/",len(reps),"missing",sorted(set(reps)-ok),
              "feasible by number of ordinary ports",sorted(Counter(sum(x<j for x in t) for t in ok).items()),
              flush=True)

# Look only for public graph-generator/catalogue resources distributed as package data.
resources = []
for d in distributions():
    for rel in d.files or ():
        name = Path(str(rel)).name.lower()
        if (name in ('namedgraphs.h','specialgraphsatlas.txt','smallgraphs.py','gengraph.c')
            or name.endswith(('.g6','.s6','.graph6','.sparse6'))
            or ('snark' in name and not name.endswith('.pyc'))):
            resources.append((d.metadata['Name'],str(rel)))
print("packaged graph catalogues",resources[:120])
```
