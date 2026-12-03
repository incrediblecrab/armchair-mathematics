```python
import itertools
from collections import Counter
import networkx as nx
import numpy as np

# All costs are nonnegative: the zero-cost slice of a min-plus product
# is exactly the Boolean product of the zero-cost slices.
radii = (1, 1, 2, 3)
G = nx.cycle_graph(16)
G.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
for p,(u,v) in enumerate([(0,2),(1,3),(7,15)],16):
    G.remove_edge(u,v)
    G.add_edges_from([(u,p),(p,v)])
dist = dict(nx.all_pairs_shortest_path_length(G))
ports = (16,17,18)
print("port distances", [dist[u][v] for u,v in itertools.combinations(ports,2)])

forbid = [[sum(1 << v for v in range(19) if v != u and dist[u][v] <= r)
           for r in radii] for u in range(19)]
balls = [[[sum(1 << v for v in range(19) if dist[p][v] == d)
           for d in range(r)] for r in radii] for p in ports]
C = [0]*4
words = {}
count = 0
def visit(left):
    global count
    if not left:
        count += 1
        key = tuple(tuple(next((d for d,B in enumerate(balls[j][c]) if B & C[c]),r)
                          for c,r in enumerate(radii)) for j in range(3))
        if key not in words:
            words[key] = ''.join(str(next(c for c in range(4) if C[c] >> u & 1))
                                 for u in range(19))
        return
    best = None
    scan = left
    while scan:
        bit = scan & -scan
        scan -= bit
        u = bit.bit_length()-1
        opts = [c for c in range(4) if not C[c] & forbid[u][c]]
        if not opts:
            return
        if best is None or len(opts) < len(best):
            chosen,best = bit,opts
    for c in best:
        C[c] ^= chosen
        visit(left ^ chosen)
        C[c] ^= chosen
visit((1<<19)-1)
assert words
P = sorted({p for key in words for p in key})
index = {p:i for i,p in enumerate(P)}
W = np.zeros((len(P),)*3,dtype=bool)
for key in words:
    W[tuple(index[p] for p in key)] = True
K = np.all(np.array(P)[:,None,:]+1+np.array(P)[None,:,:] > radii,axis=2)
E = np.flatnonzero(W.any(axis=(0,1)))
n = len(E)
KE = K[np.ix_(E,E)]
print("block colourings / triples / profile counts by port",
      count,len(words),[len({key[i] for key in words}) for i in range(3)])

# A[e,b,b'] includes a block with predecessor profile b and external
# profile E[e], and the seam from its successor port to predecessor b'.
A = np.stack([W[:,:,e].T @ K for e in E])
T = np.zeros((n,n,n),bool)
for b,f in itertools.product(range(n),repeat=2):
    T[b,f,:] = np.any(A & (A[b] @ A[f]).T,axis=(1,2))
# U[i,f,r] includes compatibility from the previous forward profile i.
U = (KE @ T.reshape(n,-1)).reshape(n*n,n)
def column(rung):
    return (U @ rung @ U.T).reshape(n,n,n,n).transpose(0,2,1,3).reshape(n*n,n*n)
M = column(KE)
D = [column(K[E,:] @ W[:,:,p] @ K[E,:].T) for p in E]
print("triangle triples / cut states / ordinary entries",int(T.sum()),n*n,int(M.sum()))
print("marked entries histogram",sorted(Counter(int(d.sum()) for d in D).items()))

Z = np.eye(n*n,dtype=bool)
for k in range(1,13):
    good = np.array([np.any(d & Z.T) for d in D])
    ok = K[:,E] @ good
    hubs = W & ok[:,None,None] & ok[None,:,None] & ok[None,None,:]
    print("k, entries of M^(k-1), closing p, feasible hub triples",
          k,int(Z.sum()),int(good.sum()),int(hubs.sum()))
    Znext = Z @ M
    if np.array_equal(Znext,Z):
        print("fixed power at exponent",k-1)
        break
    Z = Znext

# Seek one common cut state and hub-facing profile on all three arms.
# A common diagonal entry lets the ordinary column repeat any number of times.
for t,p in enumerate(E):
    loop = np.flatnonzero(M.diagonal() & D[t].diagonal())
    ok = K[:,p]
    hs = np.argwhere(W & ok[:,None,None] & ok[None,:,None] & ok[None,None,:])
    if len(loop) and len(hs):
        h = tuple(P[i] for i in hs[0])
        i,j = divmod(int(loop[0]),n)
        print("common-loop certificate target: upper cut, lower cut, p, hub word",
              P[E[i]],P[E[j]],P[p],words[h])
        break
```
