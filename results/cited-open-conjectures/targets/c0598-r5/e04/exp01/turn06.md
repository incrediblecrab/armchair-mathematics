```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import networkx as nx
import numpy as np

# Separate-K seed with mask 0 throughout K. Use the Petersen graph as
# a certified three-cop subgraph of K. Enumerate *all* ways one boundary
# vertex w can contact it when w has a neighbor anticomplete to Petersen.
pairs = list(combinations(range(5), 2))
P = nx.Graph()
P.add_nodes_from(range(10))
P.add_edges_from((i,j) for i,j in combinations(range(10),2)
                 if set(pairs[i]).isdisjoint(pairs[j]))

def pathcount(G, nvertices):
    nb = {v: sum(1 << x for x in G[v]) for v in G}
    full = sum(1 << x for x in G)
    def dfs(v, left, k):
        if k == nvertices:
            return 1
        z = left & nb[v]
        total = 0
        while z:
            b = z & -z
            z -= b
            total += dfs(b.bit_length()-1, left & ~nb[v], k+1)
        return total
    t = sum(dfs(v, full ^ (1 << v), 1) for v in G)
    assert t % 2 == 0
    return t//2

perms = [[pairs.index(tuple(sorted((f[i],f[j])))) for i,j in pairs]
         for f in permutations(range(5))]
def orbit(m):
    return {sum(1 << p[i] for i in range(10) if m >> i & 1) for p in perms}

def game(G, d, robber=None):
    V = sorted(G)
    n = len(V)
    assert n <= 63
    nb = [[j for j,y in enumerate(V) if x == y or G.has_edge(x,y)] for x in V]
    N = np.array([sum(1 << j for j in L) for L in nb], dtype=np.uint64)
    R = set(V) if robber is None else set(robber)
    D = np.full((n,)*d, sum(1 << i for i,v in enumerate(V) if v in R), dtype=np.uint64)
    for i in range(d):
        sh = [1]*d
        sh[i] = n
        D &= ~N.reshape(sh)
    reps = tuple(np.array(i) for i in zip(*combinations_with_replacement(range(n),d)))
    history = []
    while True:
        t = D[reps]
        history.append((sum(int(s).bit_count() for s in t),int(np.count_nonzero(t))))
        E = np.zeros_like(D)
        for j in range(n):
            if V[j] in R:
                E |= ((D >> j) & np.uint64(1))*N[j]
        for i in range(d):
            T = np.moveaxis(E,i,0)
            E = np.moveaxis(np.stack([np.bitwise_and.reduce(T[L],axis=0) for L in nb]),0,i)
        E &= D
        if np.array_equal(D,E):
            return history
        D = E

def completion(S, blow):
    # 0..5 induce the marked C6; w=6 is complete to that cycle.
    # Core vertex i has representative 7+i. Substitute a C4 at each
    # missed core vertex when blow=True, to realize the hole for w.
    G = nx.cycle_graph(6)
    G.add_edges_from((6,i) for i in range(6))
    blocks = [[7+i] for i in range(10)]
    new = 17
    for i in range(10):
        if blow and i not in S:
            blocks[i] += list(range(new,new+3))
            new += 3
            nx.add_cycle(G,blocks[i])
        if i in S:
            G.add_edges_from((6,x) for x in blocks[i])
    for i,j in P.edges:
        G.add_edges_from((v,u) for v in blocks[i] for u in blocks[j])
    return G, blocks

seen = set()
counts = Counter()
details = []
for m in range(1,1024):
    if m in seen:
        continue
    orb = orbit(m)
    seen.update(orb)
    weight = len(orb)
    S = {i for i in range(10) if m >> i & 1}
    H = P.copy()
    H.add_edges_from((10,i) for i in S)
    H.add_edge(10,11)
    if pathcount(H,6):
        counts["has P6"] += weight
        continue
    residual = P.subgraph(set(P)-S)
    cyclic = bool(nx.cycle_basis(residual))
    counts["allowed"] += weight
    counts["allowed with residual cycle"] += cyclic*weight
    if len(S) == 10:
        continue
    G,blocks = completion(S,True)
    K = set(G)-set(range(7))
    assert K in list(nx.connected_components(G.subgraph(set(G)-{0}-set(G[0]))))
    assert nx.diameter(G.subgraph(K)) <= 4
    assert pathcount(G,6) == 0
    # Produce a residual hole for EVERY possible second guard u, not
    # just for 3 and the P5 midpoint. For a guard in block i use the
    # six nonneighbors of i in the quotient; they induce a C6.
    for u in G:
        if u == 6:
            W = blocks[min(set(P)-S)]
        else:
            i = next((h for h,L in enumerate(blocks) if u in L),0)
            W = [blocks[j][0] for j in sorted(set(P)-{i}-set(P[i]))]
        assert set(W)<= K-{u}-set(G[u])
        assert len(W) in (4,6) and nx.is_connected(G.subgraph(W))
        assert all(t==2 for _,t in G.subgraph(W).degree())
    g2 = game(G,2)
    confined = game(G,2,K)
    g3 = game(G,3)
    counts["completions (labeled masks)"] += weight
    counts["two mobile evade in K"] += weight*bool(confined[-1][1])
    counts["two unrestricted evade in G"] += weight*bool(g2[-1][1])
    counts["three unrestricted evade in G"] += weight*bool(g3[-1][1])
    details.append((m,weight,len(S),len(G),len(G.edges),confined[-1],g2[-1],g3[-1]))
print("Petersen masks:",sorted(counts.items()))
print("representative mask, orbit weight, |S|, |G|, edges, final (states,openings) for confined2, global2, global3:")
for row in details:
    print(*row)
```
