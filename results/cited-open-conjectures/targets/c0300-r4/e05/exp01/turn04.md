```python
import itertools as it
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

def g6(G):
    return nx.to_graph6_bytes(G, header=False).decode().strip()

def invariant(G):
    return (G.number_of_edges(), tuple(sorted(tuple(sorted(Counter(d.values()).items()))
                for _, d in nx.all_pairs_shortest_path_length(G))))

def add(G, buckets, reps):
    bucket = buckets[invariant(G)]
    if not any(nx.is_isomorphic(G, H) for H in bucket):
        bucket.append(G)
        reps.append(G)
        return True
    return False

def rotations(G):
    ok, P = nx.check_planarity(G)
    assert ok
    seen = set()
    faces = [P.traverse_face(u, v, seen) for u, v in P.edges() if (u,v) not in seen]
    return P, faces

def grow_triangulations(prev):
    out, buckets = [], defaultdict(list)
    for G in prev:
        P, _ = rotations(G)
        w = len(G)
        for u in G:
            nei = list(P.neighbors_cw_order(u))
            for i, j in it.combinations(range(len(nei)), 2):
                J = G.copy()
                J.remove_edges_from((u,v) for v in nei[i+1:j])
                J.add_edges_from((w,v) for v in nei[i:j+1]+[u])
                add(J,buckets,out)
    return out

def dual(G):
    _, faces = rotations(G)
    idx = {(u,v): i for i, f in enumerate(faces) for u,v in zip(f, f[1:]+f[:1])}
    K = nx.Graph()
    K.add_nodes_from(range(len(faces)))
    K.add_edges_from((i,idx[v,u]) for (u,v),i in idx.items())
    return K

def alpha(G):
    a = [sum(1<<v for v in G[u]) for u in range(len(G))]
    @lru_cache(None)
    def f(m):
        if not m:
            return 0
        v = min((v for v in range(len(a)) if m>>v&1), key=lambda v:(a[v]&m).bit_count())
        r = m^(1<<v)
        take = 1+f(r&~a[v])
        return take if (m&a[v]).bit_count()<2 else max(take,f(r))
    return f((1<<len(a))-1)

def subdivisions(K, n):
    k = len(K)
    E = list(K.edges())
    em = [(1<<u)|(1<<v) for u,v in E]
    faces3 = [sum(1<<i for i,(u,v) in enumerate(E) if u in t and v in t)
              for t in (set(c) for c in nx.enumerate_all_cliques(K) if len(c)==3)]
    def walk(start, used, once, twice, left):
        if not left:
            if all(t & (once|twice) for t in faces3):
                H = K.copy()
                w = k
                for i,(u,v) in enumerate(E):
                    if ((once|twice)>>i)&1:
                        H.remove_edge(u,v)
                        if (twice>>i)&1:
                            nx.add_path(H,[u,w,w+1,v])
                            w += 2
                        else:
                            nx.add_path(H,[u,w,v])
                            w += 1
                yield H
            return
        if left > k-used.bit_count():
            return
        for i in range(start,len(E)):
            if not used & em[i]:
                yield from walk(i+1,used|em[i],once|1<<i,twice,left-1)
                if left >= 2:
                    yield from walk(i+1,used|em[i],once,twice|1<<i,left-2)
    yield from walk(0,0,0,0,n-k)

known = [
    "OhdGKC??H?_@?H?C_?G@@", "OhdGKC??H?a@?H?C_?G@@",
    "OhcGGc@?GCc@@@O?_?K?@", "OhcGGc@?G?_@?`?C__K@@", "OhcGGc@GI?_@?H?___K?H"
]
R, buckets = [], defaultdict(list)
for s in known:
    add(nx.from_graph6_bytes(s.encode()), buckets,R)

tri = [nx.complete_graph(4)]
for m in range(4,10):
    print("triangulations", m, len(tri), flush=True)
    for T in tri:
        K = dual(T)
        for H in subdivisions(K, 16):
            if alpha(H)==6 and add(H,buckets,R):
                print("NEW 16", g6(H), "ports", [u for u in H if H.degree(u)==2],flush=True)
        if len(R)==6:
            break
    if len(R)==6 or m==9:
        break
    tri = grow_triangulations(tri)

B = nx.cycle_graph(8)
B.add_edges_from([(0,4),(1,5)])
reps, buckets24 = [],defaultdict(list)
for H in R:
    for u in H:
        if H.degree(u)!=2:
            continue
        for v in B:
            if B.degree(v)!=2:
                continue
            G = nx.disjoint_union(H,B)
            G.add_edge(u,16+v)
            if add(G,buckets24,reps):
                assert alpha(G)==9
                print("BRIDGED 24", len(reps), g6(G),flush=True)
print("totals",len(R),"tight at 16;",len(reps),"bridged at 24")
```
