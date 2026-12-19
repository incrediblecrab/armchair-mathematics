```python
import itertools as I
import json
import tempfile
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

def expand(g,y):
    g = g.copy()
    u,v = sorted(g[y])
    z = len(g)
    g.add_edges_from([(u,z),(v,z)])
    nx.add_path(g,[y,*range(z+1,z+7),z])
    return g,z+3

def facial(g):
    ok,e = nx.check_planarity(g)
    assert ok
    seen, ans = set(),set()
    for u in e:
        for v in e[u]:
            if (u,v) not in seen:
                ans.update(I.combinations(sorted(set(e.traverse_face(u,v,seen))),3))
    return ans

def local_dist(g):
    n = len(g)
    D = np.full((n,n,2),10,dtype=np.int16)
    for u in g:
        D[u,u,0] = 0
        q = deque([(u,0)])
        while q:
            v,b = q.popleft()
            h = D[u,v,b]+1
            if h >= 10:
                continue
            for w in g[v]:
                if h < D[u,w,b^1]:
                    D[u,w,b^1] = h
                    q.append((w,b^1))
    assert min(D[u,u,1] for u in g) == 9
    return D

# Pin the first two ports, then do a forward and a backward pass to get
# the exact max-marginals for *every* choice of the third port.
def tables(g):
    n = len(g)
    h = g.copy()
    bags = []
    order = []
    while h:
        def cost(v):
            nb = list(h[v])
            return (sum(not h.has_edge(i,j) for i,j in I.combinations(nb,2)),len(nb),v)
        v = min(h,key=cost)
        nb = list(h[v])
        bags.append([v,*nb])
        order.append(v)
        h.add_edges_from(I.combinations(nb,2))
        h.remove_node(v)
    pos = {v:i for i,v in enumerate(order)}
    bags = [[B[0],*sorted(B[1:],key=pos.get)] for B in bags]
    pairs = list(I.combinations(range(n),2))
    triples = np.array(list(I.combinations(range(n),3)),dtype=int)
    lookup = np.zeros((n,n),dtype=int)
    for i,(x,y) in enumerate(pairs):
        lookup[x,y] = i
    ids = lookup[triples[:,0],triples[:,1]]
    T = np.empty((len(triples),8),dtype=np.int16)
    rules = []
    for i,B in enumerate(bags):
        states = np.arange(1<<len(B))
        bad = np.zeros(len(states),dtype=bool)
        for j,w in enumerate(B[1:],1):
            if g.has_edge(B[0],w):
                bad |= ((states&1) & (states>>j)).astype(bool)
        base = np.where(bad,-200,states&1).astype(np.int32)
        if len(B)>1:
            p = pos[B[1]]
            ps = np.arange(1<<len(bags[p]))
            index = sum(((ps>>bags[p].index(w))&1)<<j for j,w in enumerate(B[1:]))
        else:
            assert i == n-1
            p,index = None,None
        rules.append((B[0],base,p,index))
    for start in range(0,len(pairs),128):
        part = pairs[start:start+128]
        r = 4*len(part)
        pin = np.full((n,r),-1,dtype=np.int8)
        row = np.arange(r)
        for j in range(2):
            pin[np.repeat([p[j] for p in part],4),row] = (row>>j)&1
        val,up = [None]*n,[None]*n
        for i,(u,base,p,index) in enumerate(rules):
            if val[i] is None:
                val[i] = np.broadcast_to(base,(r,len(base))).copy()
            else:
                val[i] += base
            val[i][pin[u]==0,1::2] -= 200
            val[i][pin[u]==1,0::2] -= 200
            up[i] = np.maximum(val[i][:,0::2],val[i][:,1::2])
            if p is not None:
                m = up[i][:,index]
                if val[p] is None:
                    val[p] = m.copy()
                else:
                    val[p] += m
        marg = np.empty((n,len(part),8),dtype=np.int32)
        for i in reversed(range(n)):
            u,_,p,index = rules[i]
            if p is not None:
                parent = val[p] - up[i][:,index]
                for s in range(up[i].shape[1]):
                    val[i][:,2*s:2*s+2] += parent[:,index==s].max(axis=1)[:,None]
            marg[u,:,:4] = val[i][:,0::2].max(axis=1).reshape(-1,4)
            marg[u,:,4:] = val[i][:,1::2].max(axis=1).reshape(-1,4)
        ix = np.flatnonzero((ids>=start)&(ids<start+len(part)))
        T[ix] = marg[triples[ix,2],ids[ix]-start]
    T[T<0] = -99
    return triples,T

graphs = {0:reference()}
g,y = nx.cycle_graph(9),0
for d in range(2,9):
    g,y = expand(g,y)
    graphs[d] = g

# A profile stores an oriented maximum-mask relation plus the even and odd
# distances for pairs 01,02,12. Prefer an actual facial witness when tied.
profiles = {}
for d,g in graphs.items():
    D = local_dist(g)
    faces = facial(g)
    tri,T = tables(g)
    A = 13 if d==0 else 3*d+1
    assert np.all(T.max(axis=1)==A)
    cf = np.array([tuple(t) in faces for t in tri],dtype=bool)
    for p in I.permutations(range(3)):
        r = [sum(((m>>i)&1)<<p[i] for i in range(3)) for m in range(8)]
        t = T[:,r]
        rel = ((t==A) @ (1<<np.arange(8))).astype(int)
        xyz = tri[:,p]
        distances = [D[xyz[:,i],xyz[:,j],:] for i,j in I.combinations(range(3),2)]
        sig = np.column_stack([rel,*distances])
        for fixed in (True,False):
            ii = np.flatnonzero(cf==fixed)
            rows,first = np.unique(sig[ii],axis=0,return_index=True)
            for s,k in zip(rows.tolist(),ii[first]):
                key = (int(d!=0),*s)
                if key not in profiles or (fixed and not profiles[key][0]):
                    profiles[key] = (fixed,d,xyz[k].tolist(),t[k].tolist())
    print("depth or reference",d,"metric profiles accumulated",len(profiles),flush=True)

facets = [tuple(j for j in range(4) if j!=i) for i in range(4)]
pairs3 = list(I.combinations(range(3),2))
def lifted(s,F):
    return sum(1<<m for m in range(16)
               if (s>>sum(((m>>v)&1)<<j for j,v in enumerate(F)))&1)

# Any odd closed walk shorter than 9 is enough to reject an assembly.
# Distances upper-bounded separately per relation give a safe first filter:
# an odd walk of length <=7 in that optimistic metric exists no longer in reality.
def girth9(ds):
    mat = np.full((8,8),10,dtype=np.int16)
    np.fill_diagonal(mat,0)
    for F,q in zip(facets,ds):
        for j,(a,b) in enumerate(pairs3):
            u,v = F[a],F[b]
            for p in (0,1):
                for h in (0,1):
                    i,k = 2*u+h,2*v+(h^p)
                    mat[i,k] = mat[k,i] = min(mat[i,k],q[2*j+p])
    for k in range(8):
        mat = np.minimum(mat,mat[:,k,None]+mat[None,k,:])
    return min(9,min(int(mat[i,i+1]) for i in range(0,8,2)))

for fixed in (True,False):
    groups = defaultdict(list)
    for (typ,s,*q),v in profiles.items():
        if not fixed or v[0]:
            groups[typ,s].append(tuple(q))
    env = {k:tuple(map(max,zip(*vv))) for k,vv in groups.items()}
    Rs,Ss = [sorted(s for t,s in groups if t==typ) for typ in (0,1)]
    L = [{s:lifted(s,F) for s in ss} for F,ss in zip(facets,[Rs,Rs,Ss,Ss])]
    hist = Counter()
    survivors = []
    for a,b in I.product(Rs,repeat=2):
        ab = L[0][a]&L[1][b]
        for c,d in I.product(Ss,repeat=2):
            if ab & L[2][c] & L[3][d]:
                continue
            ks = [(0,a),(0,b),(1,c),(1,d)]
            h = girth9([env[k] for k in ks])
            hist[h] += 1
            if h==9:
                survivors.append([a,b,c,d])
    print("fixed" if fixed else "all", "conflict optimistic odd-girth histogram",sorted(hist.items()),
          "first survivors",survivors[:8],flush=True)
    if survivors:
        needed = {(int(i>=2),s) for row in survivors for i,s in enumerate(row)}
        print("needed groups (type,relation,#distance profiles)",
              [(t,s,len(groups[t,s])) for t,s in sorted(needed)],flush=True)

with tempfile.NamedTemporaryFile(mode="w",prefix="tetra_metrics_",suffix=".json",delete=False) as f:
    json.dump([[list(k),v] for k,v in profiles.items()],f,separators=(",",":"))
    print("metric profiles with witnesses:",f.name)
```
