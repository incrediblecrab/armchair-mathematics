```python
import os, tempfile, json, time
from collections import defaultdict, Counter
from math import gcd
import numpy as np
import networkx as nx

Z = np.load("hub_relation_p4k1_wr2.npz")
p = 65521

def invariants(G):
    s = len(G)
    vtx = [0]
    parent = {0: -1}
    for v in vtx:
        for w in G[v]:
            if w != parent[v]:
                parent[w] = v
                vtx.append(w)
    sizes = {v: 1 for v in vtx}
    matched = set()
    for v in reversed(vtx[1:]):
        w = parent[v]
        sizes[w] += sizes[v]
        if v not in matched and w not in matched:
            matched.update((w,v))
    splits = tuple(sorted(min(sizes[v], s-sizes[v]) for v in vtx[1:]))
    deg = dict(G.degree())
    L = sum(d == 1 for d in deg.values())
    ds = tuple(sorted(d for d in deg.values() if d >= 3))
    internal = [v for v in vtx if deg[v] > 1]
    core = G.subgraph(internal)
    def code(v, par):
        return "(" + "".join(sorted(code(w,v) for w in core[v] if w != par)) + ")"
    corekey = min(code(v,-1) for v in nx.center(core))
    return L, ds, splits, corekey, len(matched)//2, nx.diameter(G)

def circuits(ids, N, X, h, out):
    if len(ids) < 3:
        return
    ids = np.asarray(ids, dtype=np.int32)
    M = np.ascontiguousarray(np.vstack((N[ids].T, h[ids])) % p)
    f = len(M)-1
    r, piv = 0, []
    for j in range(len(ids)):
        nz = np.flatnonzero(M[r:f,j])
        if not len(nz):
            continue
        i = r+int(nz[0])
        M[[r,i]] = M[[i,r]]
        row = M[r] * pow(int(M[r,j]),-1,p) % p
        factors = M[:,j].copy()
        factors[r] = 0
        M -= factors[:,None]*row
        M %= p
        M[r] = row
        piv.append(j)
        r += 1
        if r == f:
            break
    active = np.flatnonzero(M[-1])
    if not len(active):
        return
    base = ids[piv]
    C = np.ascontiguousarray(M[:r,active].T)
    for k in range(1,33):
        D = (k*C+p//2) % p - p//2
        norm = np.abs(D).sum(axis=1) + k
        for a in np.flatnonzero(norm <= 320):
            nz = np.flatnonzero(D[a])
            terms = sorted([(int(base[b]),-int(D[a,b])) for b in nz] +
                           [(int(ids[active[a]]), k)])
            if sum(v for _,v in terms):
                continue
            g = 0
            for _,v in terms:
                g = gcd(g, v)
            g *= 1 if terms[0][1] > 0 else -1
            rel = tuple((i,v//g) for i,v in terms)
            if rel in out:
                continue
            ii,dd = zip(*rel)
            d = np.array(dd, dtype=object)
            if np.any(d @ N[list(ii)]) or not np.any(d @ X[list(ii)]):
                continue
            out.add(rel)

def parts(n,lo=1):
    if not n:
        yield ()
    for j in range(lo,n+1):
        for t in parts(n-j,j):
            yield (j,)+t

fd,path = tempfile.mkstemp(prefix="hub_circuits_",suffix=".json",dir=".")
os.close(fd)
print("relation archive:", os.path.basename(path), flush=True)
results = {}
for s in range(12,16):
    start = time.monotonic()
    N,X,G = [Z[f"{c}{s}"] for c in "NXG"]
    rng = np.random.default_rng(s)
    h = (X @ rng.integers(1,p,len(X[0]))) % p
    groups = defaultdict(list)
    inv = []
    for i, g in enumerate(G):
        L,ds,sp,core,match,diam = invariants(nx.from_graph6_bytes(bytes(g)))
        inv.append((L,ds,sp,core,match,diam))
        for t,key in enumerate((L,ds,sp,core,match,diam,(L,match),(L,diam),
                                (ds,diam),(ds,match),(match,diam),(core,ds))):
            groups[t,key].append(i)
    sets = sorted({tuple(v) for v in groups.values() if len(v)>=4},key=len)
    sets.extend([tuple(range(len(G))),tuple(Z[f"px{s}"])])
    out = set()
    for ids in sets:
        circuits(ids,N,X,h,out)
    for t in range(3):
        for ids in sets:
            if len(ids) >= 24:
                circuits(rng.permutation(ids),N,X,h,out)
    key = lambda rel: (sum(v for _,v in rel if v>0),len(rel),rel)
    bysize = sorted(out,key=key)
    results[s] = bysize[:300]
    with open(path,"w") as f:
        json.dump(results,f)
    print("s, groups, exact kernel trades, smallest masses and counts:",
          s,len(sets),len(out),sorted(Counter(key(d)[0] for d in out).items())[:12],
          "seconds:",round(time.monotonic()-start,1), flush=True)
    if bysize:
        rel = bysize[0]
        ii,dd = zip(*rel)
        diff = np.array(dd) @ X[list(ii)]
        col = int(np.flatnonzero(diff)[0])
        print("best (graph6, coefficient):",[(G[i].decode(),v) for i,v in rel],
              "witness:",list(parts(s))[col],int(diff[col]),flush=True)
```
