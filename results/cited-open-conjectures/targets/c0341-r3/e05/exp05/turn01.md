```python
import itertools as it
import pickle
import tempfile
from collections import Counter
import networkx as nx
import numpy as np

def reference():
    lengths = [2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1]
    inc = {2,5,6,12,14,15,17,24,29}
    support = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
    edges = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
    g = nx.Graph()
    keep = set(range(12)) - {0,3}
    n = 12
    for i,(u,v) in enumerate(edges):
        q = lengths[i] + 2*(i in inc) - 1
        path = list(range(n,n+q))
        nx.add_path(g,[u,*path,v])
        if i in support:
            keep.update(path)
        n += q
    g = nx.convert_node_labels_to_integers(g.subgraph(keep), ordering="sorted")
    assert len(g) == 30
    return g

def expand(g,y):
    g = g.copy()
    u,v = sorted(g[y])
    z = len(g)
    g.add_edges_from([(u,z),(v,z)])
    nx.add_path(g,[y,*range(z+1,z+7),z])
    return g,z+3

def fixed_embedding_triples(g):
    ok,e = nx.check_planarity(g)
    assert ok
    seen, ans = set(),set()
    for u in e:
        for v in e[u]:
            if (u,v) not in seen:
                face = e.traverse_face(u,v,seen)
                ans.update(it.combinations(sorted(set(face)),3))
    return ans

# Integer max-sum elimination. Each original edge is checked in the bucket
# of its first eliminated endpoint. Bad assignments incur a penalty > |V|.
def buckets(g):
    h = g.copy()
    rows = []
    order = []
    while h:
        def cost(v):
            nb = list(h[v])
            return sum(not h.has_edge(i,j) for i,j in it.combinations(nb,2)),len(nb),v
        u = min(h,key=cost)
        nb = sorted(h[u])
        rows.append((u,nb))
        order.append(u)
        h.add_edges_from(it.combinations(nb,2))
        h.remove_node(u)
    bags = [[u]+sorted(nb,key=order.index) for u,nb in rows]
    out = []
    for i,(u,*sep) in enumerate(bags):
        states = np.arange(1 << (1+len(sep)))
        sel = states & 1
        bad = np.zeros(len(states),dtype=bool)
        for j,v in enumerate(sep,1):
            if g.has_edge(u,v):
                bad |= (sel & (states>>j)).astype(bool)
        base = np.where(bad,-200,sel).astype(np.int32)
        if sep:
            p = order.index(sep[0])
            ps = np.arange(1 << len(bags[p]))
            index = sum(((ps >> bags[p].index(v)) & 1) << j for j,v in enumerate(sep))
        else:
            p,index = None,None
        out.append((u,base,p,index))
    return out

def triple_tables(g):
    triples = np.array(list(it.combinations(range(len(g)),3)),dtype=np.int16)
    rules = buckets(g)
    bits = ((np.arange(8)[:,None] >> np.arange(3)) & 1).astype(np.int8)
    tables = []
    for start in range(0,len(triples),300):
        part = triples[start:start+300]
        nrows = len(part)*8
        force = np.full((len(g),nrows),-1,dtype=np.int8)
        row = np.arange(nrows)
        for j in range(3):
            force[np.repeat(part[:,j],8),row] = np.tile(bits[:,j],len(part))
        acc = [None]*len(g)
        for i,(u,base,p,index) in enumerate(rules):
            val = acc[i]
            if val is None:
                val = np.broadcast_to(base,(nrows,len(base))).copy()
            else:
                val += base
            f = force[u]
            val[f==0,1::2] -= 200
            val[f==1,0::2] -= 200
            msg = np.maximum(val[:,0::2],val[:,1::2])
            acc[i] = None
            if p is not None:
                if acc[p] is None:
                    acc[p] = msg[:,index].copy()
                else:
                    acc[p] += msg[:,index]
            else:
                assert i == len(rules)-1
                tables.append(msg.reshape(-1,8))
    t = np.concatenate(tables)
    t[t<0] = -99
    return triples,t.astype(np.int16)

perms = list(it.permutations(range(3)))
remap = np.array([[sum(((m>>i)&1)<<p[i] for i in range(3)) for m in range(8)] for p in perms])
def describe(t):
    signatures = {tuple(row) for row in t.tolist()}
    canon = {min(tuple(np.array(s)[r]) for r in remap) for s in signatures}
    rels = {sum(1<<j for j,v in enumerate(np.array(s)[r]) if v==max(s))
            for s in signatures for r in remap}
    return len(canon),rels

graphs = {"R":reference()}
g,y = nx.cycle_graph(9),0
for d in range(2,9):
    g,y = expand(g,y)
    graphs[d] = g

data = {}
relations = {}
for key,g in graphs.items():
    triples,t = triple_tables(g)
    alpha = 13 if key=="R" else 3*key+1
    assert np.all(t.max(axis=1)==alpha)
    faces = fixed_embedding_triples(g)
    co = np.array([tuple(x) in faces for x in triples])
    data[key] = (g,triples,t,co)
    a,allrel = describe(t)
    f,facerel = describe(t[co])
    relations[key] = allrel,facerel
    print(key,"n,m,alpha",len(g),g.number_of_edges(),alpha,
          "triples(all,facial)",len(t),int(co.sum()),
          "tables mod S3",a,f,"oriented max relations",len(allrel),len(facerel),flush=True)

facets = [tuple(j for j in range(4) if j!=i) for i in range(4)]
def lift(s,facet):
    return sum(1<<m for m in range(16)
               if (s>>sum(((m>>v)&1)<<j for j,v in enumerate(facet)))&1)

for which in (1,0):
    R = relations["R"][which]
    S = set.union(*(relations[d][which] for d in range(2,9)))
    L = [[lift(s,facet) for s in group] for facet,group in zip(facets,[R,R,S,S])]
    pairs = [Counter(a&b for a in L[i] for b in L[i+1]) for i in (0,2)]
    hist = Counter()
    for a,na in pairs[0].items():
        for b,nb in pairs[1].items():
            hist[(a&b).bit_count()] += na*nb
    print("fixed embedding" if which else "all triples upper search",
          "R,S oriented relations",len(R),len(S),"#joint-max corner masks histogram",dict(sorted(hist.items())))
with tempfile.NamedTemporaryFile(prefix="tetra_ports_",suffix=".pkl",delete=False) as fp:
    pickle.dump(data,fp)
    print("local data",fp.name)
```
