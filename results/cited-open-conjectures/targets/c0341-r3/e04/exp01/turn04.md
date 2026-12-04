```python
from collections import Counter, defaultdict, deque
import networkx as nx
import numpy as np

def insert(G, buckets):
    deg = dict(G.degree())
    key = tuple(sorted((deg[v], tuple(sorted(deg[u] for u in G[v]))) for v in G))
    bucket = buckets[key]
    if any(nx.is_isomorphic(G, H) for H in bucket):
        return False
    bucket.append(G)
    return True

def layers(n, lo):
    G = nx.complete_graph(4)
    for v in range(4,n):
        _, emb = nx.check_planarity(G)
        G.add_edges_from((v,w) for w in emb.traverse_face(0,next(iter(G[0]))))
    Q = deque([G])
    buckets = defaultdict(list)
    insert(G,buckets)
    while Q:
        G = Q.popleft()
        _, emb = nx.check_planarity(G)
        for u,v in G.edges():
            a,b = emb.traverse_face(u,v)[2],emb.traverse_face(v,u)[2]
            if a==b or G.has_edge(a,b):
                continue
            H = G.copy()
            H.remove_edge(u,v)
            H.add_edge(a,b)
            if insert(H,buckets):
                Q.append(H)
    layer = [H for bucket in buckets.values() for H in bucket]
    for m in range(3*n-6,lo-1,-1):
        yield m,layer
        if m==lo:
            break
        buckets = defaultdict(list)
        for G in layer:
            for u,v in G.edges():
                if min(G.degree(u),G.degree(v))<4:
                    continue
                H = G.copy()
                H.remove_edge(u,v)
                if nx.is_biconnected(H):
                    insert(H,buckets)
        layer = [H for bucket in buckets.values() for H in bucket]

def test(G,pc):
    n = len(G)
    E = sorted(tuple(sorted(e)) for e in G.edges())
    m = len(E)
    full = (1<<m)-1
    _,emb = nx.check_planarity(G)
    face = {}
    nf = 0
    for u,v in E:
        for i,j in ((u,v),(v,u)):
            if (i,j) not in face:
                f = emb.traverse_face(i,j)
                for s,t in zip(f,f[1:]+f[:1]):
                    face[s,t] = nf
                nf += 1
    keep = (1<<(nf-1))-1
    gen = [((1<<face[u,v])^(1<<face[v,u])) & keep for u,v in E]
    dist = np.full(keep+1,100,np.int8)
    dist[0] = 0
    si = np.arange(keep+1,dtype=np.int32)
    for g in gen:
        np.minimum(dist,1+dist[si^g],out=dist)
    syn = np.zeros(full+1,np.int32)
    for i,g in enumerate(gen):
        syn[1<<i:2<<i] = syn[:1<<i]^g
    syn = syn[::-1]
    tau = dist[syn]
    d = np.full(full+1,100,np.int8)
    eqs = []
    for S in range(1<<(n-1)):
        eq = sum(1<<i for i,(u,v) in enumerate(E) if not (((S>>u)^(S>>v))&1))
        h = n-m+sum(G.degree(v)-2 for v in G if S&(1<<v))
        d[eq] = -abs(h)
        eqs.append(eq)
    for i in range(m):
        q = d.reshape(-1,2,1<<i)
        x,y = q[:,0,:],q[:,1,:]
        np.minimum(x,1+y,out=x)
        np.minimum(y,1+x,out=y)
    I = np.flatnonzero((d>=2) & (7*(tau-d)<=m-n-2*d-2)).astype(np.int32)
    assert np.all(tau[I]==d[I])
    eqs = np.asarray(eqs,dtype=np.int32)
    margins = Counter()
    structure = Counter()
    unresolved = []
    if not len(I):
        return margins,structure,unresolved
    I = I[np.argsort(syn[I])]
    for group in np.split(I,1+np.flatnonzero(np.diff(syn[I]))):
        b = int(group[0])
        delta = int(d[b])
        # Each cut's disagreeing paths. All profiles in this syndrome
        # give the same collection, merely permuted over terminal cuts.
        J = eqs ^ b
        def thin(order):
            R = full
            scores = pc[J].copy()
            assert int(scores.min())==delta
            for i in order:
                bit = 1<<i
                if np.any((J[scores==delta] & bit)!=0):
                    continue
                scores -= ((J>>i)&1).astype(np.int8)
                R ^= bit
            assert int(pc[J & R].min())==delta
            return R
        R = thin(range(m))
        structure[delta,R.bit_count()-n] += len(group)
        # On retained paths F, (2k+3)delta <= m_F+2X_F.
        # 2(A-k*delta) >= n+|B|+2delta-m_F for all k.
        # Here m_F=|R|+|B intersect R|. Round upwards, not down.
        bound = (n+pc[group & (full^R)]+2*delta-R.bit_count()+1)//2
        for j in np.flatnonzero(bound<0):
            B = int(group[j])
            orders = [reversed(range(m)),
                      sorted(range(m),key=lambda i:(-((B>>i)&1),i))]
            for order in orders:
                R2 = thin(order)
                val = (n+(B & (full^R2)).bit_count()+2*delta-R2.bit_count()+1)//2
                bound[j] = max(int(bound[j]),val)
        margins.update(dict(zip(*[list(map(int,x)) for x in np.unique(bound,return_counts=True)])))
        for b0 in group[bound<0]:
            unresolved.append((E,int(b0),delta))
    return margins,structure,unresolved

for n,lo in [(8,14),(9,20)]:
    pc = np.fromiter((i.bit_count() for i in range(1<<(3*n-6))),np.int8)
    for m,layer in layers(n,lo):
        margins,structure = Counter(),Counter()
        unresolved = []
        for G in layer:
            ma,st,un = test(G,pc)
            margins.update(ma)
            structure.update(st)
            unresolved.extend(un)
        print("n,m,cores,profiles",n,m,len(layer),len(layer)*(1<<m),
              "all-k certified A-kd lower bounds",sorted(margins.items()),
              "thinned (tau,retained core edges minus n)",sorted(structure.items()),
              "unresolved",len(unresolved),unresolved[:1],flush=True)
```
