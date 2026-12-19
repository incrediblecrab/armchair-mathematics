```python
from collections import Counter, defaultdict, deque
import networkx as nx
import numpy as np

def key(G):
    deg = dict(G.degree())
    return tuple(sorted((deg[v], tuple(sorted(deg[u] for u in G[v]))) for v in G))

def insert(G, buckets):
    b = buckets[key(G)]
    if any(nx.is_isomorphic(G, H) for H in b):
        return False
    b.append(G)
    return True

def triangulations(n):
    G = nx.complete_graph(4)
    for v in range(4, n):
        _, emb = nx.check_planarity(G)
        u = next(iter(G))
        face = emb.traverse_face(u, next(iter(G[u])))
        G.add_edges_from((v, w) for w in face)
    buckets = defaultdict(list)
    insert(G, buckets)
    Q = deque([G])
    while Q:
        G = Q.popleft()
        yield G
        _, emb = nx.check_planarity(G)
        for u, v in list(G.edges()):
            a = emb.traverse_face(u, v)[2]
            b = emb.traverse_face(v, u)[2]
            if a == b or G.has_edge(a, b):
                continue
            H = G.copy()
            H.remove_edge(u, v)
            H.add_edge(a, b)
            if insert(H, buckets):
                Q.append(H)

def levels(n, lo):
    layer = list(triangulations(n))
    for m in range(3*n-6, lo-1, -1):
        yield m, layer
        if m == lo:
            break
        buckets = defaultdict(list)
        for G in layer:
            for u, v in G.edges():
                if min(G.degree(u), G.degree(v)) <= 3:
                    continue
                H = G.copy()
                H.remove_edge(u, v)
                if nx.is_biconnected(H):
                    insert(H, buckets)
        layer = [H for bucket in buckets.values() for H in bucket]

def face_generators(G, E):
    _, emb = nx.check_planarity(G)
    faces = {}
    nf = 0
    for u,v in E:
        for i,j in ((u,v),(v,u)):
            if (i,j) not in faces:
                f = emb.traverse_face(i,j)
                for s,t in zip(f,f[1:]+f[:1]):
                    faces[s,t] = nf
                nf += 1
    assert nf == len(E)-len(G)+2
    keep = (1 << (nf-1))-1
    return [((1<<faces[u,v]) ^ (1<<faces[v,u])) & keep for u,v in E], keep

def test(G, pc):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    n, m = len(G), len(E)
    full = (1<<m)-1
    gen, keep = face_generators(G,E)
    dist = np.full(keep+1, 100, np.int8)
    dist[0] = 0
    # Subset DP: a minimum dual T-join uses each dual edge at most once.
    si = np.arange(keep+1,dtype=np.int32)
    for g in gen:
        np.minimum(dist, 1+dist[si ^ g], out=dist)
    syn = np.zeros(full+1,np.int32)
    for i,g in enumerate(gen):
        syn[1<<i:2<<i] = syn[:1<<i] ^ g
    tau = dist[syn[::-1]]
    del syn

    # d(B)=min_S [n-m + sum_{v in S}(deg(v)-2) + popcount(B XOR eq(S))].
    # Compute this exact lower envelope by a Hamming distance transform.
    deg = dict(G.degree())
    d = np.full(full+1, 100, np.int8)
    terms = []
    for S in range(1<<n):
        both = eq = left = 0
        for i,(u,v) in enumerate(E):
            su,sv = (S>>u)&1,(S>>v)&1
            if su == sv:
                eq |= 1<<i
                if su:
                    both |= 1<<i
            elif su:
                left |= 1<<i
        h = n-m+sum(deg[v]-2 for v in G if S & (1<<v))
        d[eq] = min(int(d[eq]),h)
        terms.append((S.bit_count()-both.bit_count(),eq,both,left))
    for i in range(m):
        q = d.reshape(-1,2,1<<i)
        x,y = q[:,0,:],q[:,1,:]
        np.minimum(x,1+y,out=x)
        np.minimum(y,1+x,out=y)
    assert np.all(tau>=d)
    I = np.flatnonzero((d>=2) & (7*(tau-d)<=m-n-2*d-2)).astype(np.int32)
    keycounts = Counter(zip(map(int,d[I]),map(int,tau[I]-d[I])))
    if not len(I):
        return keycounts,Counter(),None
    a = (n+pc[I]-d[I])//2
    odd = np.zeros(len(I),np.int32)
    lft,rgt = odd.copy(),odd.copy()
    for c,eq,both,left in terms:
        opt = (c+pc[I & eq] == a)
        odd[opt] |= both
        lft[opt] |= left
        rgt[opt] |= full ^ (eq|left)
    crit = ((odd | I) == full) & (((lft & rgt) | (full ^ I)) == full)
    J = I[crit]
    ex = None if not len(J) else (E,int(J[0]),int(a[crit][0]),int(d[J[0]]),int(tau[J[0]]))
    return keycounts,Counter(zip(map(int,d[J]),map(int,tau[J]-d[J]))),ex

# Full eight-terminal range: smaller m cannot pass even for d=2.
# Also test the next order's triangulations. Labels distinguish edge profiles
# within each core; isomorphic cores themselves are enumerated only once.
for n,lo in [(8,14),(9,21)]:
    pc = np.fromiter((i.bit_count() for i in range(1<<(3*n-6))),np.int8)
    total = Counter()
    critical = Counter()
    examples = []
    for m,layer in levels(n,lo):
        passes,cp = Counter(),Counter()
        for G in layer:
            k,c,e = test(G,pc)
            passes.update(k)
            cp.update(c)
            if e is not None and len(examples)<6:
                examples.append(e)
        total.update(passes)
        critical.update(cp)
        print("n,m,cores,profiles:",n,m,len(layer),len(layer)*(1<<m),
              "pass",sorted(passes.items()),"critical",sorted(cp.items()),flush=True)
    print("order",n,"total pass",sorted(total.items()),"critical",sorted(critical.items()),
          "first critical examples (edges,even mask,alpha,d,tau):",examples,flush=True)
```
