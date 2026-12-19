```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

parents = [
    ("H", b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G", 7),
    ("L", b"QhfBKWFAWD`B?bA@b?GCFK_Nw??", 4),
    ("G14", b"M|eKMD_OXDF@Bb?}?", 10),
]

def edge(a,b):
    return tuple(sorted((a,b)))

def flip_certificate(G, faces, rim_edges):
    # A two-sided cover avoiding the rim keeps the whole rim proper.
    # Flip its edges incident to untouched vertices only. No marked
    # triangle loses an edge, and every untouched vertex sees a triangle
    # of original neighbors in the flipped graph.
    allowed = sorted({edge(a,b) for a,b in G.edges} - rim_edges)
    k = {e:i+1 for i,e in enumerate(allowed)}
    cnf = [[k[e] for e in allowed if v in e] for v in G]
    for f in faces:
        ids = [k[e] for e in combinations(f,2) if e in k]
        cnf.extend([-a,-b] for a,b in combinations(ids,2))
    with Solver(name="g4", bootstrap_with=cnf) as s:
        if not s.solve():
            return None
        model = set(s.get_model())
    S = {e for e in allowed if k[e] in model}
    assert set(G) == {v for e in S for v in e}
    assert all(len(S.intersection(combinations(f,2))) <= 1 for f in faces)
    for a,b in S:
        opposite = [next(v for v in f if v not in (a,b))
                    for f in faces if a in f and b in f]
        assert len(opposite) == len(set(opposite)) == 2
    return sorted(S)

def color_certificate(G, faces, rim):
    vs = sorted(G)
    idx = {v:i for i,v in enumerate(vs)}
    F = [sum(1<<idx[v] for v in f) for f in faces]
    untouched = {(1<<len(vs))-1}
    for f in F:
        untouched |= {u & ~f for u in untouched}
    pending = np.array(sorted(untouched,key=lambda u:(u.bit_count(),u)),dtype=np.int64)
    def x(v,h):
        return 4*idx[v]+h+1
    cnf = []
    for v in vs:
        cnf.append([x(v,h) for h in range(4)])
        cnf.extend([-x(v,h),-x(v,j)] for h,j in combinations(range(4),2))
    top = 4*len(vs)
    different = {}
    for a,b in G.edges:
        top += 1
        different[edge(a,b)] = top
        cnf.extend([-top,-x(a,h),-x(b,h)] for h in range(4))
    need = {}
    for v in vs:
        top += 1
        need[v] = top
        for p in combinations(range(4),2):
            cnf.append([-top]+[x(w,h) for w in G[v] for h in p])
    re = [edge(a,b) for a,b in zip(rim,rim[1:]+rim[:1])]
    cnf.extend([different[e]] for e in re)
    cnf.extend([[x(rim[0],0)],[x(rim[1],1)]])
    fe = [[different[e] for e in combinations(f,2)] for f in faces]
    failed = []
    witnesses = 0
    with Solver(name="g4", bootstrap_with=cnf) as s:
        while pending.size:
            u = int(pending[0])
            ass = {need[v] for v in vs if u>>idx[v]&1}
            for f,es in zip(F,fe):
                if not (u&f):
                    ass.update(es)
            if not s.solve(assumptions=sorted(ass)):
                failed.append(u)
                pending = pending[1:]
                continue
            model = set(s.get_model())
            c = {v:next(h for h in range(4) if x(v,h) in model) for v in vs}
            assert all(c[a]!=c[b] for a,b in re)
            defect = sum(1<<idx[v] for v in vs if len({c[w] for w in G[v]})<3)
            covers = (pending & defect)==0
            for f,tri in zip(F,faces):
                if len({c[v] for v in tri})<3:
                    covers &= (pending & f)!=0
            assert covers[0]
            witnesses += 1
            pending = pending[~covers]
    return len(untouched), witnesses, failed

for name,g6,target in parents:
    parent = nx.from_graph6_bytes(g6)
    planar, emb = nx.check_planarity(parent)
    assert planar
    seen = set()
    sphere = [tuple(sorted(emb.traverse_face(a,b,seen))) for a,b in emb.edges()
              if (a,b) not in seen]
    assert all(len(f)==3 for f in sphere)
    stats = Counter()
    residual = {}
    for d in sorted(parent):
        G = parent.copy()
        G.remove_node(d)
        assert min(dict(G.degree()).values())>=3
        rim = list(emb.neighbors_cw_order(d))
        faces = sorted(f for f in sphere if d not in f)
        re = {edge(a,b) for a,b in zip(rim,rim[1:]+rim[:1])}
        S = flip_certificate(G,faces,re)
        if S is not None:
            stats["flip-certified deletions"] += 1
            if d==target:
                print(name,d,"explicit switchable cover",S,flush=True)
        else:
            nu,nw,failed = color_certificate(G,faces,rim)
            stats["direct U classes"] += nu
            stats["direct witnesses"] += nw
            if failed:
                residual[d] = (len(failed),failed[:3])
                continue
            stats["direct-certified deletions"] += 1
        stats["certified labeled marking/profile products"] += (1<<len(faces))*5**len(rim)
    print(name,dict(stats),"residual deletions: (count, sample U masks)",
          residual,flush=True)
```
