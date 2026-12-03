```python
from collections import Counter, defaultdict
from math import isqrt
import networkx as nx
import numpy as np
import sympy as sp

atlas = nx.graph_atlas_g()
S = 10**12
weight = [0] + [isqrt(S*S // p) for p in range(1, 257)]
bins = defaultdict(dict)

def subdivide(edges, n, edge, t):
    if not t:
        return edges
    path = (edge[0], *range(n, n+t), edge[1])
    return [e for e in edges if e != edge] + list(zip(path, path[1:]))

def piece_data(edges, n):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = list(map(len, adj))
    D = []
    for v in range(n):
        row = [-1]*n
        row[v] = 0
        queue = [v]
        for u in queue:
            for w in adj[u]:
                if row[w] < 0:
                    row[w] = row[u]+1
                    queue.append(w)
        D.append(row)
    # Within a stratum, gluing doubles each terminal degree. Nonadjacency
    # makes the two corrections disjoint. Every weight is rounded DOWN.
    base = sum(weight[deg[u]*deg[v]] for u, v in edges)
    correction = [sum(weight[2*deg[u]*deg[v]] - weight[deg[u]*deg[v]]
                      for v in adj[u]) for u in range(n)]
    return deg, D, list(map(max, D)), base, correction

generated = marked = 0
for idx, graph in enumerate(atlas):
    n = len(graph)
    if not 4 <= n <= 7 or graph.number_of_edges() < n or not nx.is_connected(graph):
        continue
    edges = sorted(tuple(sorted(e)) for e in graph.edges())
    for edge, t in [(None, 0)] + [(e, t) for e in edges for t in (2, 5, 8)]:
        N = n+t
        deg, D, ecc, base, correction = piece_data(subdivide(edges, n, edge, t), N)
        generated += 1
        for a in range(N):
            for b in range(a+1, N):
                d = D[a][b]
                if d < 2 or deg[a] != deg[b]:
                    continue
                x, y = D[a], D[b]
                p, q = sorted(zip(x, y)), sorted(zip(y, x))
                if p == q:
                    continue
                u, v = (a, b) if p < q else (b, a)
                sig = tuple(sorted(set(zip(D[u], D[v], ecc))))
                group = bins[deg[a], d]
                lo = base + correction[a] + correction[b]
                rec = group.get(sig)
                if rec is None:
                    group[sig] = [1, lo, (idx, edge, t, u, v)]
                else:
                    rec[0] += 1
                    if lo < rec[1]:
                        rec[1:] = [lo, (idx, edge, t, u, v)]
                marked += 1
print("unmarked constructions, eligible markings, metric signatures:",
      generated, marked, sum(map(len, bins.values())), flush=True)

def frontier(sig):
    pts = sorted({(x,y) for x,y,_ in sig}, reverse=True)
    ans = []
    for x,y in pts:
        if not ans or y > ans[-1][1]:
            ans.append((x,y))
    return tuple(ans)

def unpack(desc):
    idx, edge, t, a, b = desc
    g = atlas[idx]
    edges = sorted(tuple(sorted(e)) for e in g.edges())
    return subdivide(edges, len(g), edge, t), a, b

def certificate(A, B):
    result = []
    histograms = []
    for flip in (0, 1):
        g = nx.Graph()
        next_id = 2
        for side, (edges, a, b) in enumerate((A, B)):
            ids = {a: side*flip, b: 1-side*flip}
            for v in sorted({v for e in edges for v in e} - {a,b}):
                ids[v] = next_id
                next_id += 1
            g.add_edges_from((ids[u],ids[v]) for u,v in edges)
        ev = [max(nx.single_source_shortest_path_length(g,v).values())
              for v in range(next_id)]
        histograms.append(Counter(tuple(sorted((g.degree(u),g.degree(v))))
                                  for u,v in g.edges()))
        result.append((min(ev), ev))
    assert histograms[0] == histograms[1]
    h = histograms[0]
    R = sum(c/sp.sqrt(u*v) for (u,v),c in h.items())
    return result, sorted(h.items()), R

ctrl = ([(0,1),(1,2),(2,3),(3,4),(4,0),(4,5)], 0, 2)
control = certificate(ctrl, ctrl)
assert [r for r,_ in control[0]] == [2,3]
print("positive control:", control, flush=True)

# Equal terminal distances imply no path within either piece is shortened.
# For v on side A, its farthest distance into B is
# max_w min(x_v+x_w, y_v+y_w) (swap coordinates of w for the flip).
# Thus sig preserves both radii against EVERY partner in the stratum.
# Multiplicities count all original markings; taking minimum lower
# bounds per signature gives a rigorous lower bound for every pair.
jumps = Counter()
best = {}
signature_pairs = 0
for key, group in sorted(bins.items()):
    sigs = list(group)
    counts = np.array([group[s][0] for s in sigs], dtype=np.int64)
    lower = np.array([group[s][1] for s in sigs], dtype=np.int64)
    W = [frontier(s) for s in sigs]
    ws = list(dict.fromkeys(W))
    wi = {w:i for i,w in enumerate(ws)}
    types = np.array([wi[w] for w in W])
    k = len(sigs)
    signature_pairs += k*(k+1)//2
    shape = (k, max(map(len,sigs)))
    X = np.zeros(shape, dtype=np.int16)
    Y = X.copy()
    E = np.full(shape, 100, dtype=np.int16)
    for i,s in enumerate(sigs):
        X[i,:len(s)], Y[i,:len(s)], E[i,:len(s)] = zip(*s)
    axis = np.arange(1+max(int(X.max()),int(Y.max())), dtype=np.int16)
    F = np.empty((2,len(ws),k),dtype=np.int16)
    for j,w in enumerate(ws):
        far = np.maximum.reduce([np.minimum(axis[:,None]+u,axis[None,:]+v)
                                 for u,v in w])
        F[0,j] = np.maximum(E,far[X,Y]).min(axis=1)
        F[1,j] = np.maximum(E,far[Y,X]).min(axis=1)
    for i,s in enumerate(sigs):
        straight, crossed = np.minimum(F[:,types[i:],i], F[:,types[i],i:])
        delta = np.abs(straight-crossed)
        multiplicity = counts[i]*counts[i:]
        multiplicity[0] = int(counts[i])*(int(counts[i])+1)//2
        for j in np.unique(delta):
            jumps[int(j)] += int(multiplicity[delta == j].sum())
        gap = lower[i] + lower[i:] - S*np.maximum(straight,crossed).astype(np.int64)
        for label, eligible in (("overall", np.arange(len(gap))),
                                ("radius-changing", np.flatnonzero(delta))):
            if not len(eligible):
                continue
            j = int(eligible[np.argmin(gap[eligible])])
            val = int(gap[j])
            if label not in best or val < best[label][0]:
                best[label] = (val, group[s][2], group[sigs[i+j]][2],
                               (int(straight[j]),int(crossed[j])), key)

print("same-stratum unordered construction pairs:", sum(jumps.values()),
      "signature pairs:", signature_pairs, "absolute radius jumps:", sorted(jumps.items()))
for label,(lo,a,b,radii,key) in best.items():
    A,B = unpack(a),unpack(b)
    result,h,R = certificate(A,B)
    assert tuple(r for r,_ in result) == radii
    print(label, "rigorous family-wide margin lower bound:", sp.Rational(lo,S),
          "stratum (terminal degree,distance):", key)
    print("pieces (edge list, terminal 0, terminal 1):", A, B)
    print("straight/crossed (radius, eccentricities):", result,
          "common degree histogram:", h, "R:", R, "higher-radius margin:", R-max(radii))
```
