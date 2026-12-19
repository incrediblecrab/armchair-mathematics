```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

r = (1,1,2,3)
C = nx.Graph()
for cycle in [(0,3,9,2,1,8),(4,7,12),(5,6,13)]:
    nx.add_cycle(C,cycle)
C.add_edges_from([(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)])
labels = ("13","14","15","23","24","25","35","45")
Q = nx.Graph()
Q.add_nodes_from(range(8))
Q.add_edges_from((i,j) for i,j in combinations(range(8),2)
                 if set(labels[i]).isdisjoint(labels[j]))
ports = {"C":(1,3,9,8),"Q":(6,2,7,5),"D":(0,10,6,7)}
D = nx.union(C,nx.relabel_nodes(Q,{v:v+14 for v in Q}))
D.add_edges_from((u,14+v) for u,v in zip(ports["C"],ports["Q"]))
D.remove_edges_from([(0,10),(6,7)])
graphs = {"C":C,"D":D,"Q":Q}

def cnf(g):
    n = len(g)
    ds = dict(nx.all_pairs_shortest_path_length(g))
    clauses = []
    for v in range(n):
        clauses.append([4*v+c+1 for c in range(4)])
        clauses.extend([-4*v-c-1,-4*v-d-1] for c,d in combinations(range(4),2))
    for v,w in combinations(range(n),2):
        clauses.extend([-4*v-c-1,-4*w-c-1] for c in range(4) if ds[v][w]<=r[c])
    return ds,clauses

P = {}
cols = {}
canon = {}
adj = {}
orders = list(permutations(range(4)))
for name,g in graphs.items():
    p = ports[name]
    ds,clauses = cnf(g)
    balls = [[[v for v in g if ds[u][v]<r[c]] for c in range(4)] for u in p]
    profiles = {}
    count = 0
    with Solver(name="g4",bootstrap_with=clauses) as s:
        while s.solve():
            m = s.get_model()
            col = tuple(next(c for c in range(4) if m[4*v+c]>0) for v in range(len(g)))
            s.add_clause([-4*v-c-1 for v,c in enumerate(col)])
            prof = tuple(tuple(min((ds[u][v] for v in balls[j][c] if col[v]==c),
                                   default=r[c]) for c in range(4))
                         for j,u in enumerate(p))
            profiles.setdefault(prof,col)
            count += 1
    P[name] = np.asarray(list(profiles),dtype=np.int8)
    cols[name] = list(profiles.values())
    aut = {tuple(p.index(f[u]) for u in p)
           for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()}
    canon[name] = {o:min(tuple(f[j] for j in o) for f in aut) for o in orders}
    adj[name] = [(a,b) for a,b in combinations(range(4),2) if g.has_edge(p[a],p[b])]
    print(name,"internal, profiles, port group:",count,len(profiles),len(aut),flush=True)
assert len(cols["Q"])==108

types = sorted(set(tuple(row) for arr in P.values() for pr in arr for row in pr))
tidx = {p:i for i,p in enumerate(types)}
tid = {name:np.array([[tidx[tuple(row)] for row in pr] for pr in arr])
       for name,arr in P.items()}
types = np.array(types)
compat = (types[:,None,:]+types[None,:,:]>=r).all(axis=2)

@lru_cache(None)
def edge_ok(s,u,t,v):
    return compat[tid[s][:,u,None],tid[t][None,:,v]]

def counts_by_order(names):
    reps = [Counter(canon[t].values()) for t in names]
    configs = Counter()
    for orders3 in product(*reps):
        # Swap the names of the two edges of any double seam, at both ends.
        images = []
        for flip in product(range(2),repeat=3):
            img = []
            for i,(name,o) in enumerate(zip(names,orders3)):
                l,h = flip[(i-1)%3],flip[i]
                img.append(canon[name][(o[l],o[1-l],o[2+h],o[3-h])])
            images.append(tuple(img))
        configs[min(images)] += np.prod([rep[o] for rep,o in zip(reps,orders3)])
    assert sum(configs.values())==24**3
    return configs

def ring_support(names,order):
    ok = [np.ones(len(cols[t]),dtype=bool) for t in names]
    rel, mate = {}, {}
    for i in range(3):
        j = (i+1)%3
        a,b = min(i,j),max(i,j)
        for t in range(2):
            u,v = order[i][2+t],order[j][t]
            mate[i,u],mate[j,v] = (j,v),(i,u)
            x,y = (u,v) if a==i else (v,u)
            allow = edge_ok(names[a],x,names[b],y)
            if t==0:
                rel[a,b] = allow.copy()
            else:
                rel[a,b] &= allow
    for i,name in enumerate(names):
        for u,v in adj[name]:
            a,x = mate[i,u]
            b,y = mate[i,v]
            if a>b:
                a,b,x,y = b,a,y,x
            bx = P[names[a]][:,x,3]==0
            by = P[names[b]][:,y,3]==0
            if a==b:
                ok[a] &= ~(bx & by)
            else:
                rel[a,b] &= ~(bx[:,None] & by[None,:])
    xy = [int.from_bytes(row,"little")
          for row in np.packbits(rel[0,1],axis=1,bitorder="little")]
    xq = rel[0,2] & ok[0][:,None]
    yq = np.packbits(rel[1,2] & ok[1][:,None],axis=0,bitorder="little")
    support = []
    for z in range(len(cols["Q"])):
        ys = int.from_bytes(yq[:,z].tobytes(),"little")
        support.append(bool(ok[2][z] and ys and
                            any(xy[x]&ys for x in np.flatnonzero(xq[:,z]))))
    return support

def intact(names,order):
    g = nx.Graph()
    offset = []
    n = 0
    for name in names:
        offset.append(n)
        g.add_edges_from((u+n,v+n) for u,v in graphs[name].edges())
        n += len(graphs[name])
    for i in range(3):
        j = (i+1)%3
        for t in range(2):
            u = ports[names[i]][order[i][2+t]]
            v = ports[names[j]][order[j][t]]
            g.add_edge(offset[i]+u,offset[j]+v)
    assert len(g)==n and nx.is_connected(g) and all(d==3 for _,d in g.degree())
    return g,offset[2]

for cap in ["C","D"]:
    names = (cap,cap,"Q")
    configs = counts_by_order(names)
    orbit_hist, labelled_hist = Counter(), Counter()
    worst = None
    worst_wit = None
    for order,weight in sorted(configs.items()):
        support = ring_support(names,order)
        nclose = sum(support)
        orbit_hist[nclose] += 1
        labelled_hist[nclose] += weight
        g,start = intact(names,order)
        ds,clauses = cnf(g)
        wit = None
        with Solver(name="g4",bootstrap_with=clauses) as s:
            for z,col in enumerate(cols["Q"]):
                sat = s.solve(assumptions=[4*(start+v)+c+1 for v,c in enumerate(col)])
                assert sat==support[z],(names,order,z,sat,support[z])
                if sat and wit is None:
                    m = s.get_model()
                    wit = tuple(next(c for c in range(4) if m[4*v+c]>0)
                                for v in range(len(g)))
            if not nclose:
                assert not s.solve()
                print("ZERO: names, L0 L1 R0 R1 indices per lobe:",names,order,flush=True)
        if worst is None or nclose<worst[0]:
            worst = nclose,order
            minima = None if wit is None else [
                min((ds[v][w] for v,w in combinations(range(len(g)),2) if wit[v]==wit[w]==c),
                    default=float("inf")) for c in range(4)]
            assert minima is None or all(d>h for d,h in zip(minima,r))
            worst_wit = (None if wit is None else "".join(map(str,wit))),minima
    print(names,"reduced configurations, raw orders:",len(configs),sum(configs.values()))
    print("Q closing-state histogram (count: reduced configs):",sorted(orbit_hist.items()))
    print("Q closing-state histogram (count: raw configs):",sorted(labelled_hist.items()))
    print("minimum, port-index orders:",worst,"witness, distances:",worst_wit,flush=True)
```

