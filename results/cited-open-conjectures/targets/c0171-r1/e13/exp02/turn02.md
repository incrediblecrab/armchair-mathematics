```python
from collections import Counter
from functools import lru_cache
from math import isqrt
from random import Random
import networkx as nx
import numpy as np
import sympy as sp

# Include partners of DIFFERENT terminal degrees and terminal distances.
atlas = nx.graph_atlas_g()
S = 10**12
wt = [0] + [isqrt(S*S // p) for p in range(1, 145)]
rows, centers, fronts = {}, {}, {}

def intern(table, key):
    return table.setdefault(key, len(table))

@lru_cache(None)
def center_id(points):
    keep = []
    for x, y, e in points:  # lexicographic order
        if not any(b <= y and f <= e for _, b, f in keep):
            keep.append((x, y, e))
    return intern(centers, tuple(keep))

@lru_cache(None)
def front_id(p):
    keep = []
    for x, y in reversed(p):
        if not keep or y > keep[-1][1]:
            keep.append((x, y))
    return intern(fronts, tuple(keep))

def edges_for(edges, n, edge, t):
    if not t:
        return edges
    path = (edge[0], *range(n, n+t), edge[1])
    return [e for e in edges if e != edge] + list(zip(path, path[1:]))

def process(idx, edge, t, edges, n):
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    k = list(map(len, adj))
    D = []
    for a in range(n):
        d = [-1]*n
        d[a] = 0
        q = [a]
        for u in q:
            for v in adj[u]:
                if d[v] < 0:
                    d[v] = d[u]+1
                    q.append(v)
        D.append(d)
    marks = []
    for a in range(n):
        for b in range(a+1,n):
            h = D[a][b]
            if h < 2 or k[a] != k[b]:
                continue
            p = tuple(sorted(zip(D[a],D[b])))
            q = tuple(sorted(zip(D[b],D[a])))
            if p < q:
                marks.append((a,b,h,front_id(p)))
            elif q < p:
                marks.append((b,a,h,front_id(q)))
    if not marks:
        return
    base = sum(wt[k[u]*k[v]] for u,v in edges)
    corr = [[0]+[sum(wt[(k[u]+g)*k[v]]-wt[k[u]*k[v]] for v in adj[u])
                 for g in range(1,7)] for u in range(n)]
    E = list(map(max,D))
    M = np.array(D, dtype=np.int8)
    A,B,H,_ = zip(*marks)
    X,Y = M[list(A)], M[list(B)]
    via = np.minimum(X[:,:,None]+Y[:,None,:],Y[:,:,None]+X[:,None,:])
    # Inside this piece a shortest path either stays, or uses the other
    # piece as one terminal-to-terminal shortcut of length h.
    eff = {h:np.minimum(M,via+h).max(axis=2).tolist()
           for h in range(2,max(H))}
    for j,(a,b,d,w) in enumerate(marks):
        previous = None
        cs = []
        for h in range(2,d+1):
            e = E if h == d else eff[h][j]
            if e != previous:
                c = center_id(tuple(sorted(set(zip(D[a],D[b],e)))))
                previous = e
            cs.append(c)
        key = (k[a],d,w,tuple(cs))
        rec = rows.get(key)
        if rec is None:
            rec = rows[key] = [0,[10**18]*7,[None]*7]
        rec[0] += 1
        desc = (idx,edge,t,a,b)
        for g in range(1,7):
            lo = base+corr[a][g]+corr[b][g]
            if lo < rec[1][g]:
                rec[1][g],rec[2][g] = lo,desc

for idx,G in enumerate(atlas):
    n = len(G)
    if not 4 <= n <= 7 or G.number_of_edges() < n or not nx.is_connected(G):
        continue
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    process(idx,None,0,edges,n)
    for edge in edges:
        for t in (2,5,8):
            process(idx,edge,t,edges_for(edges,n,edge,t),n+t)

keys = list(rows)
records = list(rows.values())
count = np.array([r[0] for r in records],dtype=np.int64)
assert int(count.sum()) == 524586
print("markings, full metric profiles, center profiles, witness frontiers:",
      int(count.sum()),len(keys),len(centers),len(fronts),flush=True)

K,D,W = np.array([key[:3] for key in keys],dtype=np.intp).T
C = np.zeros((len(keys),int(D.max())+1),dtype=np.intp)
for i,(_,d,_,cs) in enumerate(keys):
    C[i,2:d+1] = cs
    C[i,d+1:] = cs[-1]
L = np.array([r[1] for r in records],dtype=np.int64)
shape = (len(centers),max(map(len,centers)))
X = np.zeros(shape,dtype=np.int8)
Y = X.copy()
E = np.full(shape,80,dtype=np.int8)
for cs,i in centers.items():
    X[i,:len(cs)],Y[i,:len(cs)],E[i,:len(cs)] = zip(*cs)

# Between pieces a simple shortest path switches sides only once.
# Dominated witness pairs and dominated center triples cannot affect max/min.
axis = np.arange(16,dtype=np.int8)
F = np.empty((len(fronts),2,len(centers)),dtype=np.int8)
for w,j in fronts.items():
    far = np.maximum.reduce([np.minimum(axis[:,None]+a,axis[None,:]+b) for a,b in w])
    F[j,0] = np.maximum(E,far[X,Y]).min(axis=1)
    F[j,1] = np.maximum(E,far[Y,X]).min(axis=1)

def radii(i,j):
    ca,cb = C[i,D[j]],C[j,D[i]]
    return tuple(np.minimum(F[W[j],f,ca],F[W[i],f,cb]) for f in (0,1))

def unpack(desc):
    idx,edge,t,a,b = desc
    G = atlas[idx]
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    return edges_for(edges,len(G),edge,t),a,b

def certificate(i,j):
    A = unpack(records[i][2][K[j]])
    B = unpack(records[j][2][K[i]])
    result,hist = [],[]
    for f in (0,1):
        G = nx.Graph()
        n = 2
        for side,(edges,a,b) in enumerate((A,B)):
            ids = {a:side*f,b:1-side*f}
            for v in sorted({v for e in edges for v in e}-{a,b}):
                ids[v] = n
                n += 1
            G.add_edges_from((ids[u],ids[v]) for u,v in edges)
        ev = [max(nx.single_source_shortest_path_length(G,v).values()) for v in range(n)]
        result.append((min(ev),ev))
        hist.append(Counter(tuple(sorted((G.degree(u),G.degree(v)))) for u,v in G.edges()))
    assert hist[0] == hist[1]
    assert tuple(r for r,_ in result) == radii(i,j)
    assert sum(c*wt[u*v] for (u,v),c in hist[0].items()) == L[i,K[j]]+L[j,K[i]]
    return A,B,result,hist[0]

rng = Random(621)
for _ in range(150):
    certificate(rng.randrange(len(keys)),rng.randrange(len(keys)))

jumps,best = Counter(),{}
for i in range(len(keys)):
    j = np.arange(i,len(keys))
    st,cr = radii(i,j)
    delta = np.abs(st-cr)
    mult = count[i]*count[i:]
    mult[0] = int(count[i])*(int(count[i])+1)//2
    gap = L[i,K[i:]]+L[i:,K[i]]-S*np.maximum(st,cr).astype(np.int64)
    for z in range(int(delta.max())+1):
        ids = np.flatnonzero(delta == z)
        if not ids.size:
            continue
        jumps[z] += int(mult[ids].sum())
        b = int(ids[np.argmin(gap[ids])])
        val = int(gap[b])
        if z not in best or val < best[z][0]:
            best[z] = val,i,i+b
total = sum(jumps.values())
assert total == 524586*524587//2
print("all unordered construction pairs:",total,
      "absolute radius jumps:",sorted(jumps.items()),flush=True)
for z,(val,i,j) in sorted(best.items()):
    A,B,result,hist = certificate(i,j)
    R = sum(c/sp.sqrt(u*v) for (u,v),c in hist.items())
    print("jump",z,"rigorous lower bound on R-r_high:",sp.Rational(val,S),
          "strata:",keys[i][:2],keys[j][:2])
    print("pieces:",A,B,"BFS (radius,eccentricities):",result,
          "common histogram:",sorted(hist.items()),"R:",R,
          "witness margin:",R-max(r for r,_ in result),flush=True)
```
