```python
import itertools as I
from collections import Counter, defaultdict, deque
import networkx as nx
import numpy as np

def reference():
    L = [2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1]
    inc = {2,5,6,12,14,15,17,24,29}
    H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
    g = nx.Graph()
    keep = set(range(12)) - {0,3}
    n = 12
    for i,(u,v) in enumerate(sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())):
        path = list(range(n,n+L[i]+2*(i in inc)-1))
        nx.add_path(g,[u,*path,v])
        if i in H:
            keep.update(path)
        n += len(path)
    return nx.convert_node_labels_to_integers(g.subgraph(keep),ordering="sorted")

graphs = {0:reference()}
g,y = nx.cycle_graph(9),0
for d in range(2,9):
    g = g.copy()
    u,v = g[y]
    z = len(g)
    g.add_edges_from([(u,z),(v,z)])
    nx.add_path(g,[y,*range(z+1,z+7),z])
    graphs[d] = g
    y = z+3

def facial(g):
    ok,e = nx.check_planarity(g)
    assert ok
    seen,tri = set(),set()
    for u in e:
        for v in e[u]:
            if (u,v) not in seen:
                tri.update(I.combinations(sorted(set(e.traverse_face(u,v,seen))),3))
    return sorted(tri)

def tables(g,tri):
    h = g.copy()
    bags = []
    while h:
        def cost(v):
            nb = list(h[v])
            return sum(not h.has_edge(i,j) for i,j in I.combinations(nb,2)),len(nb),v
        u = min(h,key=cost)
        nb = list(h[u])
        bags.append([u,*nb])
        h.add_edges_from(I.combinations(nb,2))
        h.remove_node(u)
    pos = {B[0]:i for i,B in enumerate(bags)}
    bags = [[B[0],*sorted(B[1:],key=pos.get)] for B in bags]
    rules = []
    for i,(u,*sep) in enumerate(bags):
        st = np.arange(2<<len(sep))
        legal = np.ones(len(st),dtype=bool)
        for j,w in enumerate(sep,1):
            if g.has_edge(u,w):
                legal &= (st & (st>>j) & 1)==0
        base = np.where(legal,st&1,-200).astype(np.int32)
        if sep:
            p = pos[sep[0]]
            ps = np.arange(1<<len(bags[p]))
            index = sum(((ps>>bags[p].index(v))&1)<<j for j,v in enumerate(sep))
        else:
            assert i==len(g)-1
            p,index = None,None
        rules.append((u,base,p,index))
    out = []
    for start in range(0,len(tri),128):
        part = np.array(tri[start:start+128])
        row = np.arange(len(part)*8)
        f = np.full((len(g),len(row)),-1,dtype=np.int8)
        for j in range(3):
            f[np.repeat(part[:,j],8),row] = (row>>j)&1
        acc = {}
        for i,(u,base,p,ix) in enumerate(rules):
            a = np.broadcast_to(base,(len(row),len(base))).copy()
            if i in acc:
                a += acc.pop(i)
            a[f[u]==0,1::2] -= 200
            a[f[u]==1,0::2] -= 200
            msg = np.maximum(a[:,::2],a[:,1::2])
            if p is None:
                out.extend(msg.reshape(-1,8).tolist())
            elif p in acc:
                acc[p] += msg[:,ix]
            else:
                acc[p] = msg[:,ix].copy()
    return out

def parity(g,u):
    ds = {(u,0):0}
    q = deque(ds)
    while q:
        v,b = q.popleft()
        for w in g[v]:
            if (w,b^1) not in ds:
                ds[w,b^1] = ds[v,b]+1
                q.append((w,b^1))
    return ds

pairs = list(I.combinations(range(3),2))
P = [(p,[sum(((m>>i)&1)<<p[i] for i in range(3)) for m in range(8)])
     for p in I.permutations(range(3))]
groups = [defaultdict(dict),defaultdict(dict)]
spaced = {}
for d,g in graphs.items():
    tri = facial(g)
    ds = {u:parity(g,u) for u in g}
    for xyz,t in zip(tri,tables(g,tri)):
        A = 13 if d==0 else 3*d+1
        assert max(t)==A
        if d not in spaced and all(ds[a][b,0]>=6 and ds[a][b,1]>=3
                                   for a,b in I.combinations(xyz,2)):
            spaced[d] = (d,xyz,tuple(t))
        for p,r in P:
            ports = tuple(xyz[i] for i in p)
            T = tuple(t[j] for j in r)
            rel = sum((x==A)<<i for i,x in enumerate(T))
            e = sum((ds[ports[a]][ports[b],1]==1)<<i for i,(a,b) in enumerate(pairs))
            b2 = sum((ds[ports[a]][ports[b],0]==2)<<i for i,(a,b) in enumerate(pairs))
            groups[int(d!=0)][rel].setdefault(e | (b2<<3),(d,ports,T))

F = [tuple(j for j in range(4) if j!=i) for i in range(4)]
E = list(I.combinations(range(4),2))
idx = [[sum(((m>>v)&1)<<j for j,v in enumerate(f)) for m in range(16)] for f in F]
opt,lift = [],[]
for i,f in enumerate(F):
    group = groups[int(i>=2)]
    lift.append({s:sum(((s>>j)&1)<<m for m,j in enumerate(idx[i])) for s in group})
    opts = {}
    for s,opts0 in group.items():
        vals = []
        for flags,rep in opts0.items():
            if any(k!=flags and (k&flags)==k for k in opts0):
                continue
            h = sum(((flags>>(3*q+j))&1) << (6*q+E.index((f[a],f[b])))
                    for q in range(2) for j,(a,b) in enumerate(pairs))
            vals.append((h,rep))
        opts[s] = vals
    opt.append(opts)

# A triangle either uses three corner-to-corner edges, or a corner-to-corner
# edge and a two-step walk back. The pieces themselves contain no triangles.
triangle_bits = [sum(1<<E.index(e) for e in I.combinations(f,2)) for f in F]
def triangle(h):
    e = h&63
    return (e & (h>>6)) or any((e&t)==t for t in triangle_bits)

hist = Counter()
example = None
for s in I.product(*(x.keys() for x in opt)):
    if lift[0][s[0]] & lift[1][s[1]] & lift[2][s[2]] & lift[3][s[3]]:
        continue
    for (a,wa),(b,wb),(c,wc),(d,wd) in I.product(*(o[k] for o,k in zip(opt,s))):
        if not triangle(a|b|c|d):
            hist["admits triangle-free realization"] += 1
            w = (wa,wb,wc,wd)
            if example is None or sum(x[0] for x in w)<sum(x[0] for x in example):
                example = w
            break
    else:
        hist["forced triangle"] += 1
assert sum(hist.values())==622
print("fixed-embedding conflict relation quadruples:",dict(hist))

def inspect(label,pieces):
    G = nx.Graph()
    weights = Counter()
    n = 4
    for f,(d,ports,T) in zip(F,pieces):
        mp = dict(zip(ports,f))
        for v in sorted(graphs[d]):
            if v not in mp:
                mp[v] = n
                n += 1
            weights[mp[v]] += 1
        G.add_edges_from((mp[u],mp[v]) for u,v in graphs[d].edges())
    vals = []
    for m in range(16):
        entries = [p[2][ix[m]] for p,ix in zip(pieces,idx)]
        vals.append(sum(entries) if min(entries)>=0 else None)
    A = max(v for v in vals if v is not None)
    W = weights.total()
    og = min(parity(G,u)[u,1] for u in G)
    assert nx.check_planarity(G)[0] and len(G)==n
    print(label,"faces in omitted-corner order 0,1,2,3")
    for d,ports,T in pieces:
        print("  depth (0=R), ordered ports, table:",d,ports,[v if v>=0 else None for v in T])
    print("  planar, n, edges, odd girth, W, A, score:",True,n,G.number_of_edges(),og,W,A,3*W-7*A)
    print("  corner maxima:",vals)
    return og,W,A

if example is not None:
    og,W,A = inspect("positive-score near miss",example)
    assert og==5 and 3*W-7*A==3
if 0 in spaced and 8 in spaced:
    og,W,A = inspect("largest eligible W/A in the requested depth range",
                     (spaced[0],spaced[0],spaced[8],spaced[8]))
    assert (og,W,A)==(9,176,76)
```
