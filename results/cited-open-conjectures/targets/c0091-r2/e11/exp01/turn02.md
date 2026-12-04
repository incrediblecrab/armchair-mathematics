```python
from pathlib import Path
import tempfile, hashlib, itertools as it, importlib.util, shutil
import numpy as np
import networkx as nx
wdir = next(p for p in Path.cwd().glob("shore_ring_*/rings.py")).parent
exec((wdir/"rings.py").read_text())
print("canonicalisation libraries:",{p:bool(importlib.util.find_spec(p)) for p in ("pynauty","igraph","rdkit","sage","rustworkx","pysat")})
import ctypes.util
print("system libraries:",{p:ctypes.util.find_library(p) for p in ("nauty","bliss","igraph")})
atlas = [g for g in nx.graph_atlas_g() if len(g)>=4 and nx.is_connected(g)
         and sorted(dict(g.degree()).values())==[2]*4+[3]*(len(g)-4)]
rel = {}
for g in atlas:
    for pi,x in zip(perms,oriented(shore(g))):
        rel.setdefault(x,(g,pi))
def ring(pieces):
    G = nx.Graph()
    groups = []
    for g,pi in pieces:
        off = len(G)
        G.add_edges_from((u+off,v+off) for u,v in g.edges)
        ports = sorted(v for v in g if g.degree(v)==2)
        groups.append([off+ports[j] for j in pi])
    for i,grp in enumerate(groups):
        G.add_edges_from(zip(grp[2:],groups[(i+1)%len(groups)][:2]))
    return G
def direct(G,q):
    from pysat.solvers import Solver
    def var(v,c): return 1+v*q+c
    with Solver(name='g3') as s:
        for v in G:
            s.add_clause([var(v,c) for c in range(q)])
            for a,b in it.combinations(range(q),2): s.add_clause([-var(v,a),-var(v,b)])
        for u,v in G.edges:
            for c in range(q): s.add_clause([-var(u,c),-var(v,c)])
        for v in G:
            a,b,c = G[v]
            for t in range(q): s.add_clause([-var(a,t),-var(b,t),-var(c,t)])
            for x,y,z in it.permutations(range(q),3):
                s.add_clause([-var(a,x),-var(b,y),-var(c,z)])
        if not s.solve(): return None
        m=set(s.get_model())
        ans=tuple(next(i for i in range(q) if var(v,i) in m) for v in range(len(G)))
        assert all(ans[u]!=ans[v] for u,v in G.edges) and all(len({ans[u] for u in G[v]})==2 for v in G)
        return ans
a,b=next((a,b) for a,b in it.product(rel,repeat=2) if not prod(a,b)&D)
G=ring([rel[a],rel[b]])
print("first zero:",[(nx.to_graph6_bytes(g,header=False).strip(),pi) for g,pi in [rel[a],rel[b]]],
      nx.to_graph6_bytes(G,header=False).strip(),direct(G,4))
print("orbit diagram check:", (a & transpose(b)).bit_count(), "full labelled:",
      np.trace((dec(a)[O].astype(int) @ dec(b)[O].astype(int))))
print("bits in D:",D.bit_count(),"orbit ids in diagonal:",sorted(set(np.diag(O))))
print("representatives:",[states[i] for i in reps],"roundtrip",all(np.array_equal(dec(enc(dec(x))),dec(x)) for x in rel))
for g in atlas:
    print("seed",nx.to_graph6_bytes(g,header=False).strip(), min(shore(g).bit_count(),K))
```

