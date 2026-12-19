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
    for v in range(4, n):
        _, emb = nx.check_planarity(G)
        f = emb.traverse_face(0, next(iter(G[0])))
        G.add_edges_from((v, w) for w in f)
    buckets = defaultdict(list)
    insert(G, buckets)
    queue = deque([G])
    while queue:
        G = queue.popleft()
        _, emb = nx.check_planarity(G)
        for u, v in G.edges():
            a = emb.traverse_face(u, v)[2]
            b = emb.traverse_face(v, u)[2]
            if a == b or G.has_edge(a, b):
                continue
            H = G.copy()
            H.remove_edge(u, v)
            H.add_edge(a, b)
            if insert(H, buckets):
                queue.append(H)
    layer = [H for bucket in buckets.values() for H in bucket]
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

def inspect(G, pc):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    n, m = len(G), len(E)
    full = (1 << m) - 1
    _, emb = nx.check_planarity(G)
    face = {}
    nf = 0
    for u, v in E:
        for i, j in ((u, v), (v, u)):
            if (i, j) not in face:
                f = emb.traverse_face(i, j)
                for s, t in zip(f, f[1:] + f[:1]):
                    face[s, t] = nf
                nf += 1
    assert nf == m-n+2
    keep = (1 << (nf-1)) - 1
    gens = [((1 << face[u,v]) ^ (1 << face[v,u])) & keep for u,v in E]
    dist = np.full(keep+1, 100, np.int8)
    dist[0] = 0
    si = np.arange(keep+1, dtype=np.int32)
    syn = np.zeros(full+1, np.int32)
    for i, g in enumerate(gens):
        np.minimum(dist, 1 + dist[si ^ g], out=dist)
        syn[1<<i:2<<i] = syn[:1<<i] ^ g
    syn = syn[::-1]  # syndrome of the length-1 paths; B marks length-2 paths
    tau = dist[syn]

    K = 1 << (n-1)
    cuts = np.zeros(K, np.int32)
    h = np.full(K, n-m, np.int16)
    for v in range(n-1):
        star = sum(1 << i for i, e in enumerate(E) if v in e)
        cuts[1<<v:2<<v] = cuts[:1<<v] ^ star
        h[1<<v:2<<v] = h[:1<<v] + G.degree(v)-2
    # Exact independence deficit: minimize Hamming distance to an equality
    # mask plus its terminal-set offset, over complementary terminal sets.
    eq = full ^ cuts
    d = np.full(full+1, 100, np.int8)
    d[eq] = -np.abs(h)
    for i in range(m):
        q = d.reshape(-1, 2, 1<<i)
        x, y = q[:,0,:], q[:,1,:]
        np.minimum(x, 1+y, out=x)
        np.minimum(y, 1+x, out=y)
    assert np.all(tau >= d)
    I = np.flatnonzero((d >= 2) & (7*(tau-d) <= m-n-2*d-2)).astype(np.int32)
    if not len(I):
        return Counter(), Counter(), []
    assert np.all(tau[I] == d[I])
    _, first, inv = np.unique(syn[I], return_index=True, return_inverse=True)
    inv = inv.ravel()
    delta = d[I[first]]
    J = eq[None,:] ^ I[first,None]
    assert np.all(pc[J].min(axis=1) == delta)

    # In each syndrome, preserve the minimum disagreement over ALL cuts,
    # deleting whole paths when possible. This certifies a length inequality
    # on retained paths alone, without bounding k or the subdivision lengths.
    def retained(order):
        R = np.full(len(first), full, np.int32)
        cost = pc[J].copy()
        for i in order:
            present = ((J >> i) & 1).astype(np.int8)
            drop = ~np.any((cost == delta[:,None]) & (present != 0), axis=1)
            R ^= drop.astype(np.int32) << i
            cost -= drop[:,None] * present
        assert np.all(pc[J & R[:,None]].min(axis=1) == delta)
        return R[inv]

    def margin(R):
        return (n + pc[I & (full ^ R)] + 2*d[I] - pc[R] + 1)//2

    lb = margin(retained(range(m)))
    if np.any(lb < 0):
        lb = np.maximum(lb, margin(retained(reversed(range(m)))))
    counts = lambda z: Counter(dict(zip(*[list(map(int, x)) for x in np.unique(z, return_counts=True)])))
    unresolved = [(E, int(b), (n+int(b).bit_count()-int(d[b]))//2, int(d[b]))
                  for b in I[lb < 0]]
    return counts(d[I]), counts(lb), unresolved

# Finish the missing nine-terminal nontriangulations. On nine terminals
# m<15 cannot pass even with d=2 and tau=d. Every eligible core augments
# to a simple planar triangulation; deleting its added edges in reverse
# preserves biconnectivity and minimum degree at least three.
pc = np.fromiter((i.bit_count() for i in range(1<<19)), np.int8)
all_surv, all_lb = Counter(), Counter()
total_cores = total_profiles = total_unresolved = 0
for m, layer in layers(9, 15):
    if m > 19:
        assert len(layer) == {21:50, 20:258}[m]
        continue
    surv, bounds = Counter(), Counter()
    unresolved = []
    for G in layer:
        s, b, u = inspect(G, pc)
        surv.update(s)
        bounds.update(b)
        unresolved.extend(u)
    total_cores += len(layer)
    total_profiles += len(layer)*(1<<m)
    total_unresolved += len(unresolved)
    all_surv.update(surv)
    all_lb.update(bounds)
    print("m,cores,profiles:", m, len(layer), len(layer)*(1<<m),
          "survivors by d:", sorted(surv.items()),
          "all-k A-kd lower bounds:", sorted(bounds.items()),
          "unresolved:", len(unresolved), unresolved[:2], flush=True)
print("Previously untested nine-terminal layers combined:", total_cores, "cores,",
      total_profiles, "profiles; survivors", sorted(all_surv.items()),
      "lower bounds", sorted(all_lb.items()), "unresolved", total_unresolved)
```
