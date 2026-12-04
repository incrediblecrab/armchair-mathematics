```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

def canon(t):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in t)

# Entries are (port0, port1, exterior0, exterior1).
pat = [t for t in product(range(4), repeat=4)
       if canon(t) == t and t[0] != t[2] and t[1] != t[3]]
assert len(pat) == 7
rev = [pat.index(canon((b,a,d,c))) for a,b,c,d in pat]
flip = [sum(1 << rev[i] for i in range(7) if m >> i & 1) for m in range(128)]
cap = sum(1 << i for i,t in enumerate(pat) if t[2] == t[3])
graphs = dict(P=nx.petersen_graph(), B=nx.complete_bipartite_graph(3,3),
              D=nx.complete_graph(4))
print("patterns", pat, "cap mask", cap, flush=True)

def edge(a,b):
    return (a,b) if a < b else (b,a)

def templates(g):
    edges = sorted(edge(a,b) for a,b in g.edges())
    parent = edges[0]
    aut = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    assert len({(f[parent[0]], f[parent[1]]) for f in aut}) == 2*len(edges)
    stab = [f for f in aut if edge(f[parent[0]],f[parent[1]]) == parent]
    for k in range(3):
        for cuts in combinations(edges[1:], k):
            orbit_min = min(tuple(sorted(edge(f[a],f[b]) for a,b in cuts)) for f in stab)
            if cuts == orbit_min:
                yield parent, cuts

def transfer(g, parent, cuts):
    n = len(g)
    slots = (parent,) + cuts
    h = g.copy()
    faces = []
    for j,(a,b) in enumerate(slots):
        x,y = n+2*j,n+2*j+1
        h.remove_edge(a,b)
        h.add_edges_from(((a,x),(b,y)))
        faces.append((a,b,x,y) if j == 0 else (x,y,a,b))
    N = len(h)
    assert N <= 16
    ids = iter(range(1,10000))
    eq = {ab:next(ids) for ab in combinations(range(N),2)}
    def E(a,b):
        return eq[edge(a,b)]
    cnf = []
    for a,b,c in combinations(range(N),3):
        u,v,w = E(a,b),E(a,c),E(b,c)
        cnf.extend(([-u,-v,w],[-u,v,-w],[u,-v,-w]))
    cnf.extend([-E(a,b)] for a,b in h.edges())
    for i in range(n):
        pairs = [E(a,b) for a,b in combinations(h[i],2)]
        assert len(pairs) == 3
        cnf.extend((pairs, [-x for x in pairs]))
    selectors = []
    for face in faces:
        row = []
        for t in pat:
            s = next(ids)
            row.append(s)
            for i,j in combinations(range(4),2):
                v = E(face[i],face[j])
                cnf.append([-s, v if t[i] == t[j] else -v])
        cnf.append(row)
        selectors.append(row)

    # In four-colour mode, different equivalence classes must use disjoint
    # nonempty subsets of four labels. Singleton subsets suffice conversely.
    limit = next(ids)
    labels = [[next(ids) for _ in range(4)] for _ in range(N)]
    for i,row in enumerate(labels):
        cnf.append([-limit] + row[:min(i+1,4)])
    for (a,b),v in eq.items():
        for x,y in zip(labels[a],labels[b]):
            cnf.append([-x,-y,v])

    raw = np.zeros((128,128), dtype=np.uint8)
    tables, counts = [], []
    total = 0
    with Minisat22(bootstrap_with=cnf) as s:
        for mode in (limit,-limit):
            while s.solve(assumptions=[mode]):
                pos = set(x for x in s.get_model() if x > 0)
                picked = [next(i for i,v in enumerate(row) if v in pos)
                          for row in selectors]
                r,*children = picked
                a,b = ([1 << t for t in children] + [0,0])[:2]
                raw[a,b] |= 1 << r
                total += 1
                s.add_clause([-row[i] for row,i in zip(selectors,picked)])
            # Keep projections already found: every <=4 witness is a <=16 witness.
            counts.append(total)
            V = raw.copy()
            for bit in (1,2,4,8,16,32,64):
                W = V.reshape(-1,2,bit,128)
                W[:,1,:,:] |= W[:,0,:,:]
                W = V.reshape(128,-1,2,bit)
                W[:,:,1,:] |= W[:,:,0,:]
            tables.append(V)
    return tables,counts

rules = []
for name,g in graphs.items():
    stats = Counter()
    for parent,cuts in templates(g):
        (lo,hi),cnt = transfer(g,parent,cuts)
        rules.append((name,parent,cuts,lo,hi))
        stats[len(cuts),"templates"] += 1
        stats[len(cuts),4] += cnt[0]
        stats[len(cuts),16] += cnt[1]
    print(name, "arity: (templates, 4-projections, 16-projections)",
          [(k,stats[k,"templates"],stats[k,4],stats[k,16]) for k in range(3)], flush=True)

# A table pair is encoded as mask4 + 128*mask16. Explicitly include both
# orientations of the parent interface. Children may use different orientations.
known, size = {}, {}
roots = set()
candidate = None
roundno = 0
while True:
    roundno += 1
    old = sorted(known, key=lambda x:(size[x],x))
    new, costs = {}, {}
    for ri,(name,parent,cuts,lo,hi) in enumerate(rules):
        k = len(cuts)
        if k and not old:
            continue
        xs,ys = (old if k else [0]), (old if k == 2 else [0])
        x,y = np.array(xs), np.array(ys)
        L = lo[np.ix_(x%128,y%128)].astype(np.int32)
        H = hi[np.ix_(x//128,y//128)].astype(np.int32)
        assert not np.any(L & ~H)
        vals,first = np.unique(L+128*H, return_index=True)
        for val,idx in zip(vals.tolist(),first.tolist()):
            kids = (xs[idx//len(ys)],ys[idx%len(ys)])[:k]
            cost = len(graphs[name]) + sum(size[z] for z in kids)
            for reflect in (False,True):
                out = flip[val%128]+128*flip[val//128] if reflect else val
                record = (ri,reflect,kids)
                if out not in known and cost < costs.get(out,float("inf")):
                    new[out],costs[out] = record,cost
                if name == "P":
                    roots.add(out)
                    if (out//128)&cap and not ((out%128)&cap):
                        if candidate is None or cost < candidate[0]:
                            candidate = cost,out,record
    known.update(new)
    size.update(costs)
    print("round",roundno,"new",len(new),"total",len(known),
          "P-root pairs",len(roots),flush=True)
    if candidate or not new:
        break

def dump(S):
    return sorted((z%128,z//128) for z in S)
print("reachable pairs",dump(known))
print("P-root pairs",dump(roots))
print("P-root pairs by (cap accepts at 4, cap accepts at 16)",
      sorted(Counter((bool((z%128)&cap),bool((z//128)&cap)) for z in roots).items()))
if candidate:
    cost,z,record = candidate
    G = nx.Graph()
    def build(rec):
        ri,ref,kids = rec
        name,p,cs,_,_ = rules[ri]
        g = graphs[name]
        off = len(G)
        G.add_nodes_from(range(off,off+len(g)))
        G.add_edges_from((off+a,off+b) for a,b in g.edges() if edge(a,b) not in (p,)+cs)
        desc = []
        for (a,b),child in zip(cs,kids):
            (u,v),tree = build(known[child])
            G.add_edges_from(((off+a,u),(off+b,v)))
            desc.append(((a,b),tree))
        ports = tuple(off+i for i in (p[::-1] if ref else p))
        return ports,(name,p,ref,(desc or ()))
    (a,b),tree = build(record)
    n = len(G)
    assert n == cost
    G.add_edges_from((n+i,n+j) for i,j in combinations(range(4),2) if (i,j)!=(0,1))
    G.add_edges_from(((a,n),(b,n+1)))
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    print("CANDIDATE root masks",z%128,z//128,"tree",tree)
    print("order",len(G),"graph6",repr(nx.to_graph6_bytes(G,header=False).strip().decode()))
else:
    print("FIXED POINT: no separation in the entire family")
```
