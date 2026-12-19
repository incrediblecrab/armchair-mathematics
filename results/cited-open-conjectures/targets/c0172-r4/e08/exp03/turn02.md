```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

parents = [b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G", b"QhfBKWFAWD`B?bA@b?GCFK_Nw??"]
patterns = [(0,1,0,1), (0,1,0,2), (0,1,2,1)]

def packed(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

for code in parents:
    print("PARENT", code.decode(), flush=True)
    G = nx.from_graph6_bytes(code)
    planar, emb = nx.check_planarity(G)
    assert planar
    seen = set()
    faces = [tuple(emb.traverse_face(u,v,seen)) for u in G for v in emb[u] if (u,v) not in seen]
    total = Counter()
    for h in G:
        rim = list(emb.neighbors_cw_order(h))
        if len(rim) < 6:
            continue
        V = sorted(set(G)-{h})
        n = len(V)
        loc = {v:i for i,v in enumerate(V)}
        N = [[loc[w] for w in G[v] if w != h] for v in V]
        F = [tuple(loc[v] for v in f) for f in faces if h not in f]
        fm = [sum(1<<v for v in f) for f in F]
        unions = {0}
        for f in fm:
            unions.update([t|f for t in unions])
        T = sorted(unions, key=lambda t:(t.bit_count(),t))
        ta = np.array(T,dtype=np.uint32)
        allT = (1<<len(T))-1
        edges = sorted({tuple(sorted(e)) for f in F for e in combinations(f,2)})
        next_id = 4*n
        act = {}
        edgeinfo = []
        uinfo = []
        def x(v,k):
            return 1+4*v+k
        with Minisat22() as sat:
            for v in range(n):
                sat.add_clause([x(v,k) for k in range(4)])
                for i,j in combinations(range(4),2):
                    sat.add_clause([-x(v,i),-x(v,j)])
            # A guarded inequality is active exactly when a marked face uses it.
            for u,v in edges:
                next_id += 1
                e = next_id
                incident = [m for f,m in zip(F,fm) if u in f and v in f]
                active = np.logical_or.reduce([(ta&m)==m for m in incident])
                act[e] = packed(active)
                edgeinfo.append((u,v,e))
                for k in range(4):
                    sat.add_clause([-e,-x(u,k),-x(v,k)])
            for v,nb in enumerate(N):
                next_id += 1
                g = next_id
                act[g] = packed((ta & (1<<v)) == 0)
                uinfo.append(g)
                for bad in combinations(range(4),min(3,len(nb))-1):
                    sat.add_clause([-g]+[x(w,k) for w in nb for k in range(4) if k not in bad])
            ereq = [[] for _ in T]
            for u,v,e in edgeinfo:
                inc = [m for f,m in zip(F,fm) if u in f and v in f]
                for i,t in enumerate(T):
                    if any((t&m)==m for m in inc):
                        ereq[i].append(e)
            histrow = []
            ncall = 0
            rarity = None
            for j in range(len(rim)):
                path = (rim+rim)[j:j+4]
                if G.has_edge(path[0],path[3]):
                    continue
                p = [loc[v] for v in path]
                other = sorted(set(range(n))-set(p))
                yes = []
                for pat in patterns:
                    pins = [x(v,k) for v,k in zip(p,pat)]
                    todo = allT
                    positive = 0
                    while todo:
                        i = todo.bit_length()-1
                        t = T[i]
                        assumptions = pins+ereq[i]+[uinfo[v] for v in other if not (t>>v)&1]
                        ncall += 1
                        stamp = allT
                        if sat.solve(assumptions=assumptions):
                            model = set(sat.get_model())
                            c = [next(k for k in range(4) if x(v,k) in model) for v in range(n)]
                            assert tuple(c[v] for v in p)==pat
                            for u,v,e in edgeinfo:
                                if c[u] == c[v]:
                                    stamp &= ~act[e]
                            for v in other:
                                if len({c[w] for w in N[v]}) < min(3,len(N[v])):
                                    stamp &= ~act[uinfo[v]]
                            positive |= stamp
                        else:
                            # Keep pins fixed; every marking that activates the
                            # remaining assumptions in this core is impossible.
                            for a in sat.get_core():
                                if a not in pins:
                                    stamp &= act[a]
                        assert (stamp>>i)&1
                        todo &= ~stamp
                    yes.append(positive)
                hist = []
                for s in range(8):
                    b = allT
                    for k,y in enumerate(yes):
                        b &= y if (s>>k)&1 else ~y
                    hist.append(b.bit_count())
                    if b:
                        i = b.bit_length()-1
                        item = (sum(w for k,w in enumerate((12,24,24)) if (s>>k)&1),
                                path, [v for k,v in enumerate(V) if not (T[i]>>k)&1], s)
                        if rarity is None or item < rarity:
                            rarity = item
                assert sum(hist)==len(T)
                histrow.append((path[0],tuple(hist)))
                total.update({s:a for s,a in enumerate(hist)})
            print("delete",h,"path-start:hist[0..7]",histrow,"minimum(example)",rarity,
                  "SAT calls",ncall,flush=True)
    print("parent aggregate profile masks", sorted(total.items()), flush=True)
```
