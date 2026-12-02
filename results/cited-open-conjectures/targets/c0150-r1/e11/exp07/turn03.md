```python
import time
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial, gcd
import networkx as nx
import numpy as np

def parts(n, lo=1):
    if not n:
        yield ()
    for j in range(lo, n+1):
        for t in parts(n-j, j):
            yield (j,)+t

def rooted(G, v, parent):
    return tuple(sorted(rooted(G,w,v) for w in G[v] if w != parent))

def opened(R):
    a = {1:1}
    for child in R:
        b = {}
        for u,x in a.items():
            for v,y in attach(child):
                k = u+v
                b[k] = b.get(k,0)+x*y
        a = b
    return a

@lru_cache(maxsize=2048)
def attach(R):
    b = {}
    for k,x in opened(R).items():
        j = k&15
        h = k-j+(1<<(4*j))
        b[k] = b.get(k,0)+x
        b[h] = b.get(h,0)+x
    return tuple(b.items())

def matrices(s):
    P = list(parts(s))
    col = {sum(1<<(4*j) for j in t):i for i,t in enumerate(P)}
    D = [1]
    for j in range(1,s+1):
        D = [x-y for x,y in zip(D+[0]*j,[0]*j+D)]
    deg = s*(s-1)//2
    B = []
    for t in P:
        a = D.copy()
        for j in t:
            for k in range(j,len(a)):
                a[k] += a[k-j]
        assert not any(a[deg+1:])
        B.append(a[:deg+1])
    B = np.array(B,dtype=np.int64)
    assert int(np.abs(B).max())*2**(s-1) < 2**60
    signs = np.array([(-1)**(s-len(t)) for t in P])
    rows, graphs, inv = [], [], []
    for G in nx.nonisomorphic_trees(s):
        a = np.zeros(len(P),dtype=np.int64)
        for k,x in opened(rooted(G,0,-1)).items():
            j = k&15
            a[col[k-j+(1<<(4*j))]] += x
        assert int(a.sum()) == 2**(s-1)
        rows.append(a*signs)
        graphs.append(nx.to_graph6_bytes(G,header=False).strip().decode())
        degs = dict(G.degree())
        ds = tuple(sorted(d for d in degs.values() if d>2))
        L = sum(d==1 for d in degs.values())
        core = G.subgraph([v for v in G if degs[v]>1])
        ck = min(rooted(core,v,-1) for v in core)
        vtx, parent = [0], {0:-1}
        for v in vtx:
            for w in G[v]:
                if w != parent[v]:
                    parent[w] = v
                    vtx.append(w)
        sizes, matched = [1]*s, set()
        for v in reversed(vtx[1:]):
            w = parent[v]
            sizes[w] += sizes[v]
            if v not in matched and w not in matched:
                matched.update((w,v))
        split = tuple(sorted(min(sizes[v],s-sizes[v]) for v in vtx[1:]))
        tip = max(nx.single_source_shortest_path_length(G,0).items(),key=lambda z:z[1])[0]
        diam = max(nx.single_source_shortest_path_length(G,tip).values())
        inv.append((L,ds,ck,split,len(matched)//2,diam))
    X = np.array(rows)
    N = X@B
    assert np.all(N.sum(axis=1)==factorial(s))
    return P,X,N,graphs,inv

def canon(terms):
    t = sorted((i,v) for i,v in terms if v)
    g = gcd(*(v for _,v in t)) * (1 if t[0][1]>0 else -1)
    return tuple((i,v//g) for i,v in t)

def search(ids,N,X,h,out,p=65521):
    ids = np.asarray(ids,dtype=int)
    M = np.ascontiguousarray(np.vstack((N[ids].T,h[ids])) % p)
    f = len(M)-1
    r, piv = 0, []
    for j in range(len(ids)):
        nz = np.flatnonzero(M[r:f,j])
        if not len(nz):
            continue
        i = r+int(nz[0])
        M[[r,i]] = M[[i,r]]
        row = M[r]*pow(int(M[r,j]),-1,p)%p
        factors = M[:,j].copy()
        factors[r] = 0
        M -= factors[:,None]*row
        M %= p
        M[r] = row
        piv.append(j)
        r += 1
        if r==f:
            break
    active = np.flatnonzero(M[f])
    if not len(active):
        return
    base = ids[piv]
    C = np.ascontiguousarray(M[:r,active].T)
    for k in range(1,33):
        D = (k*C+p//2)%p-p//2
        norm = np.abs(D).sum(axis=1)+k
        for a in np.flatnonzero(norm<=640):
            rel = canon([(int(base[b]),-int(D[a,b])) for b in np.flatnonzero(D[a])] +
                        [(int(ids[active[a]]),k)])
            if rel in out:
                continue
            ii,dd = zip(*rel)
            d = np.array(dd,dtype=np.int64)
            if d.sum() or np.any(d@N[list(ii)]) or not np.any(d@X[list(ii)]):
                continue
            out.add(rel)

def fallback(N,X):
    # Primitive integer elimination gives a certified trade even if the
    # modular circuit search found none within its coefficient budget.
    piv = {}
    for i in range(len(N)):
        a = list(map(int,N[i]))
        t = {i:1}
        for j in sorted(piv):
            if not a[j]:
                continue
            b,u = piv[j]
            g = gcd(a[j],b[j])
            x,y = b[j]//g,a[j]//g
            a = [x*v-y*w for v,w in zip(a,b)]
            t = {k:x*t.get(k,0)-y*u.get(k,0) for k in t.keys()|u.keys()}
            t = {k:v for k,v in t.items() if v}
            g = gcd(*a,*t.values())
            if g>1:
                a = [v//g for v in a]
                t = {k:v//g for k,v in t.items()}
        j = next((j for j,v in enumerate(a) if v),None)
        if j is not None:
            piv[j] = a,t
        else:
            rel = canon(t.items())
            ii,dd = zip(*rel)
            d = np.array(dd,dtype=object)
            assert not sum(dd) and not np.any(d@N[list(ii)])
            if np.any(d@X[list(ii)]):
                return rel
    raise AssertionError("no specialization-only trade")

for s in range(12,16):
    start = time.monotonic()
    P,X,N,graphs,inv = matrices(s)
    rng = np.random.default_rng(s)
    h = (X@rng.integers(1,65521,X.shape[1]))%65521
    groups = defaultdict(list)
    for i,(L,ds,core,split,matching,diam) in enumerate(inv):
        for j,key in enumerate((L,ds,core,split,matching,diam,(L,matching),(L,diam),
                                (ds,diam),(ds,matching),(matching,diam),(core,ds))):
            groups[j,key].append(i)
    sets = sorted({tuple(v) for v in groups.values() if len(v)>=4},key=lambda t:(len(t),t))
    sets.append(tuple(range(len(graphs))))
    out = set()
    for trial in range(3):
        for ids in sets:
            if trial and len(ids)<12:
                continue
            ids = np.array(ids) if not trial else rng.permutation(ids)
            for block in np.array_split(ids,(len(ids)+255)//256):
                search(block,N,X,h,out)
        if time.monotonic()-start>35:
            break
    if not out:
        out.add(fallback(N,X))
    mass = lambda d: sum(v for _,v in d if v>0)
    ordered = sorted(out,key=lambda d:(mass(d),len(d),d))
    counts = Counter(mass(d) for d in out)
    print("order",s,"certified trades",len(out),"smallest mass:count",
          sorted(counts.items())[:10],"seconds",round(time.monotonic()-start,1),flush=True)
    leaves = np.array([a[0]-1 for a in inv])
    def obstruction(rel):
        ii,dd = zip(*rel)
        return (np.array(dd,dtype=object)*leaves[list(ii)])@N[list(ii)]
    lifts = [d for d in ordered if not np.any(obstruction(d))]
    print("trades with identically zero next-complement obstruction:",len(lifts),
          "smallest mass:",mass(lifts[0]) if lifts else None,flush=True)
    show = list(dict.fromkeys(ordered[:2]+lifts[:2]))
    for d in show:
        ii,dd = zip(*d)
        diff = np.array(dd,dtype=object)@X[list(ii)]
        col = int(np.flatnonzero(diff)[0])
        print("trade (NetworkX zero-based tree index, multiplicity):",d,
              "p-witness",P[col],int(diff[col]),
              "next obstruction zero",not np.any(obstruction(d)),flush=True)
    print("shortest graph6 in trade order:",[graphs[i] for i,v in ordered[0]],flush=True)
```
