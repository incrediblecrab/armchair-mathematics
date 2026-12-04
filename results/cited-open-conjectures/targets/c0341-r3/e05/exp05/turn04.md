```python
import itertools as it
from collections import Counter, defaultdict, deque
import networkx as nx
import numpy as np

def reference():
    L = [2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1]
    inc = {2,5,6,12,14,15,17,24,29}
    H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
    keep = set(range(12)) - {0,3}
    g = nx.Graph()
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
                tri.update(it.combinations(sorted(set(e.traverse_face(u,v,seen))),3))
    return sorted(tri)

def tables(g,tri):
    h = g.copy()
    bags = []
    while h:
        def cost(v):
            nb = list(h[v])
            return sum(not h.has_edge(i,j) for i,j in it.combinations(nb,2)),len(nb),v
        u = min(h,key=cost)
        nb = list(h[u])
        bags.append([u,*nb])
        h.add_edges_from(it.combinations(nb,2))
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
        acc = [None]*len(g)
        for i,(u,base,p,ix) in enumerate(rules):
            a = acc[i]
            if a is None:
                a = np.broadcast_to(base,(len(row),len(base))).copy()
            else:
                a += base
            a[f[u]==0,1::2] -= 200
            a[f[u]==1,0::2] -= 200
            msg = np.maximum(a[:,::2],a[:,1::2])
            acc[i] = None
            if p is None:
                out.extend(msg.reshape(-1,8).tolist())
            elif acc[p] is None:
                acc[p] = msg[:,ix].copy()
            else:
                acc[p] += msg[:,ix]
    return out

def distances(g,cap):
    D = {}
    for u in g:
        dist = {(u,0):0}
        queue = deque(dist)
        while queue:
            v,b = queue.popleft()
            if dist[v,b]+1>=cap:
                continue
            for w in g[v]:
                if (w,b^1) not in dist:
                    dist[w,b^1] = dist[v,b]+1
                    queue.append((w,b^1))
        for v in g:
            D[u,v] = tuple(dist.get((v,b),cap) for b in (0,1))
    return D

P = [(p,tuple(sum(((m>>i)&1)<<p[i] for i in range(3)) for m in range(8)))
     for p in it.permutations(range(3))]
types = [set(),set()]
metrics = defaultdict(dict)
for d,g in graphs.items():
    A = 13 if d==0 else 3*d+1
    typ = int(d!=0)
    tri = facial(g)
    D = distances(g,8)
    for ports,t in zip(tri,tables(g,tri)):
        assert max(t)==A
        for p,r in P:
            T = tuple(t[j] if t[j]>=0 else -200 for j in r)
            loss = tuple(A-x if x>=0 else 200 for x in T)
            types[typ].add(loss)
            s = sum((x==0)<<j for j,x in enumerate(loss))
            xyz = tuple(ports[j] for j in p)
            q = tuple(v for a,b in it.combinations(xyz,2) for v in D[a,b])
            metrics[typ,s].setdefault(q,(d,xyz,T))

faces = list(reversed(list(it.combinations(range(4),3))))
idx = np.array([[sum(((m>>v)&1)<<j for j,v in enumerate(F)) for m in range(16)] for F in faces])
def pairloss(typ,i):
    a = np.array(sorted(types[typ]),dtype=np.int16)
    return (a[:,idx[i]][:,None,:]+a[:,idx[i+1]][None,:,:]).reshape(-1,16)
X,Y = pairloss(0,0),pairloss(1,2)
loss_hist = Counter()
for start in range(0,len(X),32):
    z = (X[start:start+32,None,:]+Y[None,:,:]).min(axis=2)
    losses,counts = np.unique(z,return_counts=True)
    loss_hist.update(dict(zip(map(int,losses),map(int,counts))))
print("oriented normalized full tables R,S",list(map(len,types)),
      "full table quadruples by exact loss",sorted(loss_hist.items()),flush=True)

env = {k:tuple(map(max,zip(*v))) for k,v in metrics.items()}
def odd_bound(profiles):
    M = np.full((8,8),8,dtype=np.int16)
    np.fill_diagonal(M,0)
    for F,q in zip(faces,profiles):
        for j,(u,v) in enumerate(it.combinations(F,2)):
            for p,b in it.product(range(2),repeat=2):
                a,c = 2*u+b,2*v+(b^p)
                M[a,c] = M[c,a] = min(M[a,c],q[2*j+p])
    for k in range(8):
        M = np.minimum(M,M[:,k,None]+M[None,k,:])
    return int(np.diag(M,1)[::2].min())

groups = [[k for k in metrics if k[0]==int(i>=2)] for i in range(4)]
lift = [{k:sum(((k[1]>>int(j))&1)<<m for m,j in enumerate(ix)) for k in group}
        for ix,group in zip(idx,groups)]
sevens = []
for k in it.product(*groups):
    if not (lift[0][k[0]] & lift[1][k[1]] & lift[2][k[2]] & lift[3][k[3]]):
        if odd_bound([env[x] for x in k])==7:
            sevens.append(k)
assert len(sevens)==8

def pareto(k):
    return [q for q in metrics[k] if not any(r!=q and all(a<=b for a,b in zip(q,r))
                                             for r in metrics[k])]
front = {k:pareto(k) for row in sevens for k in row}
attained = []
for keys in sevens:
    for qs in it.product(*(front[k] for k in keys)):
        if odd_bound(qs)==7:
            attained.append([metrics[k][q] for k,q in zip(keys,qs)])
            break
print("of the eight bound-seven conflicts, number attaining seven",len(attained))
if attained:
    pieces = min(attained,key=lambda row:(sum(d for d,_,_ in row),row))
    G = nx.Graph()
    W = Counter()
    n = 4
    for F,(d,xyz,T) in zip(faces,pieces):
        mp = dict(zip(xyz,F))
        for v in sorted(graphs[d]):
            if v not in mp:
                mp[v] = n
                n += 1
            W[mp[v]] += 1
        G.add_edges_from((mp[u],mp[v]) for u,v in graphs[d].edges())
        print("face, depth (0=reference), ports, table",F,d,xyz,[None if t<0 else t for t in T])
    values = []
    for m in range(16):
        t = [piece[2][idx[i,m]] for i,piece in enumerate(pieces)]
        values.append(sum(t) if min(t)>=0 else None)
    dd = distances(G,len(G)+2)
    og = min(dd[u,u][1] for u in G)
    A = max(v for v in values if v is not None)
    print("assembled n,m,planar,odd girth,W,A,3W-7A",len(G),G.number_of_edges(),
          nx.check_planarity(G)[0],og,W.total(),A,3*W.total()-7*A,"16 maxima",values)
    assert og==7 and nx.check_planarity(G)[0] and 3*W.total()>7*A
```
