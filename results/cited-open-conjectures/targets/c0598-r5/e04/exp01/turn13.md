```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np

# The necessity is simultaneous: for EACH possible first guard, there
# must be ONE component satisfying the tests for EVERY second guard.
# Compare the structural test with the actual two-mobile-cop game.
def game2(G, region):
    V = sorted(G)
    n = len(V)
    N = np.array([sum(1 << j for j,y in enumerate(V) if y == x or y in G[x])
                  for x in V], dtype=np.uint32)
    nb = [[j for j in range(n) if int(m) >> j & 1] for m in N]
    R = sum(1 << j for j,x in enumerate(V) if x in region)
    D = np.uint32(R) & ~(N[:,None] | N[None,:])
    while True:
        E = np.zeros_like(D)
        for j,x in enumerate(V):
            if x in region:
                E |= ((D >> j) & 1)*N[j]
        L = np.stack([np.bitwise_and.reduce(E[B], axis=0) for B in nb])
        E = D & np.stack([np.bitwise_and.reduce(L[:,B], axis=1) for B in nb], axis=1)
        if np.array_equal(D,E):
            nonempty = int(np.count_nonzero(D))
            assert nonempty in (0,n*n)
            return bool(nonempty)
        D = E

def buttons(G):
    out = Counter()
    groups = {}
    for v in sorted(G):
        structural = []
        ambient = []
        intrinsic = []
        for K in nx.connected_components(G.subgraph(set(G)-{v}-set(G[v]))):
            H = G.subgraph(K)
            if not game2(H,K):
                continue
            intrinsic.append(K)
            if all(len(Y := K-{u}-set(G[u])) >= 4
                   and not nx.is_chordal(G.subgraph(Y)) for u in G):
                structural.append(K)
            if game2(G,K):
                ambient.append(K)
                assert K in structural
        key = (bool(intrinsic), bool(structural), bool(ambient))
        groups.setdefault(key,[]).append(v)
        out[key] += 1
    return groups

pairs = list(combinations(range(6),2))
P = nx.Graph()
P.add_nodes_from(range(15))
P.add_edges_from((i,j) for i,j in combinations(range(15),2)
                 if set(pairs[i]).isdisjoint(pairs[j]))
S = {i for i,q in enumerate(pairs) if 0 in q}
D = set(P)-S
print("core witnesses: missed part diameter, P5 example, C5 example")
def induced(G, seq, cycle=False):
    return all(G.has_edge(x,y) == (j==i+1 or (cycle and i==0 and j==len(seq)-1))
               for i,x in enumerate(seq) for j,y in enumerate(seq) if i<j)
from itertools import permutations
print(nx.diameter(P.subgraph(D)),
      next([pairs[i] for i in seq] for seq in permutations(sorted(D),5) if induced(P,seq)),
      next([pairs[i] for i in seq] for seq in permutations(sorted(D),5) if induced(P,seq,True)))
for q in P:
    rem = set(P)-{q}-set(P[q])
    assert any(induced(P,seq,True) for seq in permutations(rem,4))

old = nx.cycle_graph(6)
nx.add_path(old,[2,6,7,8,4])
old.add_edges_from([(6,5),(8,1)])
G = nx.compose(old,nx.relabel_nodes(P,lambda x:9+x))
G.add_edges_from((i,9+j) for i in old if i for j in S)
T = nx.compose(nx.cycle_graph(6),nx.relabel_nodes(P,lambda x:7+x))
T.add_edges_from((6,i) for i in range(6))
T.add_edges_from((6,7+i) for i in S)
for label,H in [("touching",G),("strictly separate, mask zero",T)]:
    print(label,"first guards by (intrinsic c(K)>2, same K also has all residual holes,"
          " two ambient mobile cops lose in some K):",buttons(H),flush=True)

# Exact joint-hole status of the two seeds whose P5 is anticomplete
# to 2,3,4, when K is REQUIRED to stay separate. Complete both at
# minimum cost for the common-hole test alone. Vertices 6,10 are the
# P5 endpoints and 11,12 their common neighbors. For mask zero a
# third added vertex is necessary to connect K to the marked cycle.
def pathcount(H,k):
    A = [set(H[v]) for v in range(len(H))]
    def go(v,left,i):
        if i==k:
            return 1
        return sum(go(w,left-A[v],i+1) for w in A[v]&left)
    z = sum(go(v,set(H)-{v},1) for v in H)
    assert z%2==0
    return z//2

for mask in (0,34):
    H = nx.cycle_graph(6)
    nx.add_path(H,range(6,11))
    H.add_edges_from((v,w) for v in (11,12) for w in (6,10))
    K = set(range(6,13))
    if mask:
        H.add_edges_from((v,w) for v in K for w in (1,5))
    else:
        H.add_edges_from((13,v) for v in range(13))
    assert K in list(nx.connected_components(H.subgraph(set(H)-{0}-set(H[0]))))
    W = (6,11,10,12)
    assert induced(H,W,True) and set(W) <= K-{3,8}-set(H[3])-set(H[8])
    print("strict separate mask, additions, P5/P6, diameter K, |K-N[1]|:",
          mask,len(H)-11,[pathcount(H,k) for k in (5,6)],nx.diameter(H.subgraph(K)),
          len(K-{1}-set(H[1])))
```
