```python
import itertools as it
import networkx as nx
import numpy as np
from pysat.solvers import Solver

parents = [
    ("H", b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G", 7),
    ("L", b"QhfBKWFAWD`B?bA@b?GCFK_Nw??", 4),
    ("G14", b"M|eKMD_OXDF@Bb?}?", 10),
]

def test(name, g6, deleted):
    G = nx.from_graph6_bytes(g6)
    planar, emb = nx.check_planarity(G)
    assert planar
    seen = set()
    faces = []
    for a,b in emb.edges():
        if (a,b) not in seen:
            f = emb.traverse_face(a,b,seen)
            assert len(f) == 3
            if deleted not in f:
                faces.append(tuple(sorted(f)))
    rim = list(emb.neighbors_cw_order(deleted))
    G.remove_node(deleted)
    vs = sorted(G)
    i = {v:k for k,v in enumerate(vs)}
    n = len(vs)
    assert min(dict(G.degree()).values()) >= 3
    F = [sum(1<<i[v] for v in f) for f in faces]
    full = (1<<n)-1
    us = {full}
    for f in F:
        us |= {u & ~f for u in us}
    # Each U is exactly the set untouched by some marking. Marking all
    # triangles disjoint from U is the hardest marking with that same U.
    pending = np.array(sorted(us, key=lambda u:(u.bit_count(),u)), dtype=np.int64)
    print(name, "rim", rim, "faces", len(F), "realizable U", len(us),
          "literal marking/profile products", (1<<len(F))*5**len(rim), flush=True)

    def x(v,c): return 4*i[v]+c+1
    cnf = []
    for v in vs:
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,c),-x(v,d)] for c,d in it.combinations(range(4),2))
    t = 4*n
    edge = {}
    for a,b in G.edges:
        t += 1
        edge[tuple(sorted((a,b)))] = t
        cnf.extend([-t,-x(a,c),-x(b,c)] for c in range(4))
    need = {}
    for v in vs:
        t += 1
        need[v] = t
        for c,d in it.combinations(range(4),2):
            cnf.append([-t]+[x(w,h) for w in G[v] for h in (c,d)])
    face_edges = [[edge[p] for p in it.combinations(f,2)] for f in faces]
    for a,b in zip(rim,rim[1:]+rim[:1]):
        cnf.append([edge[tuple(sorted((a,b)))]])
    cnf.extend([[x(rim[0],0)],[x(rim[1],1)]])
    failures, sat = [], 0
    with Solver(name="g4", bootstrap_with=cnf) as s:
        while len(pending):
            u = int(pending[0])
            ass = {need[v] for v in vs if u>>i[v]&1}
            for f,es in zip(F,face_edges):
                if not (f&u):
                    ass.update(es)
            if not s.solve(assumptions=sorted(ass)):
                failures.append(u)
                pending = pending[1:]
                continue
            sat += 1
            model = set(s.get_model())
            c = {v:next(h for h in range(4) if x(v,h) in model) for v in vs}
            assert all(c[a]!=c[b] for a,b in zip(rim,rim[1:]+rim[:1]))
            defect = sum(1<<i[v] for v in vs if len({c[w] for w in G[v]})<3)
            bad = [f for f,tri in zip(F,faces) if len({c[v] for v in tri})!=3]
            covers = (pending & defect)==0
            for f in bad:
                covers &= (pending & f)!=0
            assert covers[0]
            pending = pending[~covers]
    # Such a witness works for every edge-profile assignment simultaneously:
    # distinct ends realize a row of every profile, and the rim test uses a
    # union containing the tested core neighbors and any marked-face centers.
    print(name, "all-profile witness classes", len(us)-len(failures),
          "witnesses used", sat, "remaining U", len(failures),
          "first residual untouched sets",
          [[v for v in vs if u>>i[v]&1] for u in failures[:10]], flush=True)

for args in parents:
    test(*args)
```
