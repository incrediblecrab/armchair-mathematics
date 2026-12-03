```python
import itertools as it
from functools import lru_cache
from collections import Counter
import numpy as np
import networkx as nx

I = tuple(range(6))
pairs = tuple(it.combinations(I, 2))
perms = tuple(it.permutations(I))
ds = np.array([4*a+b for a in range(4) for b in range(4) if a != b], np.uint32)
k = np.arange(12**5, dtype=np.uint32)
raw = np.ones_like(k)
for i in I[1:]:
    raw |= ds[k % 12] << (4*i)
    k //= 12

def recol(r, p):
    m = np.array([4*p[d//4]+p[d%4] for d in range(16)], np.uint32)
    t = np.zeros_like(r)
    for i in I:
        t |= m[(r >> (4*i)) & 15] << (4*i)
    return t

raw = np.sort(raw[raw <= recol(raw,(0,1,3,2))])
N = len(raw)
lut = np.full(1 << 24,-1,np.int32)
for p in it.permutations(range(4)):
    lut[recol(raw,p)] = np.arange(N,dtype=np.int32)

# The left control is two triangles. For each right copy use a square
# with two spare incidences consumed by a vertex or by a triangle.
# Test both inequivalent choices of two square corners in either case.
def piece(kind):
    if kind == 'T':
        return 3,[(0,1),(1,2),(2,0)],(0,1,2)
    j = 1 if kind.endswith('adj') else 2
    e = [(i,(i+1)%4) for i in range(4)]
    if kind.startswith('v'):
        return 5,e+[(0,4),(j,4)],tuple(i for i in range(5) if i not in (0,j))
    return 7,e+[(4,5),(5,6),(6,4),(0,4),(j,5)],tuple(i for i in range(4) if i not in (0,j))+(6,)

def double(kind):
    n,e,q = piece(kind)
    return 2*n,e+[(x+n,y+n) for x,y in e],q+tuple(x+n for x in q)

def piece_codes(kind):
    n,e,P = piece(kind)
    adj = [[] for _ in range(n)]
    for v,w in e:
        adj[v].append(w)
        adj[w].append(v)
    out = set()
    for c in it.product(range(4),repeat=n):
        if any(c[v]==c[w] for v,w in e):
            continue
        if any(len({c[w] for w in adj[v]})!=2 for v in range(n) if v not in P):
            continue
        ext = [[z for z in range(4) if z!=c[v] and
                len({z}|{c[w] for w in adj[v]})==2] for v in P]
        for b in it.product(*ext):
            out.add(sum((4*c[v]+z)<<(4*i) for i,(v,z) in enumerate(zip(P,b))))
    return np.array(sorted(out),np.uint32)

@lru_cache(None)
def base(kind):
    c = piece_codes(kind)
    T = np.zeros(N,bool)
    T[lut[c[:,None] | (c[None,:]<<12)]] = True
    return T

@lru_cache(None)
def trans(h):
    i,j = pairs[h]
    u,v = (raw>>(4*i))&15,(raw>>(4*j))&15
    a,b,c,d = u>>2,u&3,v>>2,v&3
    clear = np.uint32(0xffffff ^ ((15<<(4*i))|(15<<(4*j))))
    src,dst = [],[]
    def two(x,y,z):
        return ((x==y).astype(np.int8)+(x==z)+(y==z))==1
    for x,y in it.product(range(4),repeat=2):
        ok = (b!=d)&(x!=b)&(y!=d)&two(a,d,x)&two(c,b,y)
        s = np.flatnonzero(ok).astype(np.int32)
        t = (raw[s]&clear)|((4*b[s]+x)<<(4*i))|((4*d[s]+y)<<(4*j))
        src.append(s)
        dst.append(lut[t])
    return np.concatenate(src),np.concatenate(dst)

def rung(T,h):
    s,d = trans(h)
    U = np.zeros(N,bool)
    U[d[T[s]]] = True
    return U

prefix = tuple(pairs.index(p) for p in ((0,3),(1,3)))
L = rung(rung(base('T'),prefix[0]),prefix[1])
print("parallel triangles, table sizes before/after prefix:",int(base('T').sum()),int(L.sum()),flush=True)

def oriented(ids,p):
    r = raw[ids]
    t = np.zeros_like(r)
    for i,j in enumerate(p):
        d = (r>>(4*j))&15
        t |= (((d&3)<<2)|(d>>2)) << (4*i)
    return lut[t]

S = np.random.default_rng(413).choice(N,6144,replace=False)
probe = np.packbits(np.column_stack([L[oriented(S,p)] for p in perms]),axis=1,bitorder='little')

def expanded(kind,u,p):
    def grow(G,w):
        n,e,q = G
        q = list(q)
        for h in w:
            i,j = pairs[h]
            e = e+[(q[i],n),(q[j],n+1),(n,n+1)]
            q[i],q[j] = n,n+1
            n += 2
        return n,e,q
    n,e,q = grow(double('T'),prefix)
    m,f,r = grow(double(kind),u)
    G = nx.Graph()
    G.add_edges_from(e+[(x+n,y+n) for x,y in f]+[(q[i],n+r[p[i]]) for i in I])
    assert len(G)==n+m and nx.is_connected(G) and all(d==3 for _,d in G.degree())
    return G

def colour(G,bound):
    n = len(G)
    a = [list(G[v]) for v in range(n)]
    order = [0,1,2]
    while len(order)<n:
        X = set(order)
        order.append(max(set(range(n))-X,key=lambda v:(
            len(X.intersection(a[v])),sum(len(X.intersection(a[w])) for w in a[v]),-v)))
    c = [-1]*n
    def dfs(i,k):
        if i==n:
            return tuple(c)
        v = order[i]
        for z in range(min(k+1,bound)):
            if any(c[w]==z for w in a[v]):
                continue
            c[v]=z
            if all(any(c[t]<0 for t in a[w]) or len({c[t] for t in a[w]})==2 for w in a[v]):
                hit = dfs(i+1,max(k,z+1))
                if hit is not None:
                    return hit
            c[v]=-1
        return None
    return dfs(0,0)

for kind in ('v-adj','v-opp','tri-adj','tri-opp'):
    n,e,P = piece(kind)
    G = nx.Graph(e)
    aut = {tuple(P.index(f[v]) for v in P) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
    maps = []
    for a,b,flip in it.product(aut,aut,range(2)):
        p = tuple(i+3*flip for i in a)+tuple(i+3*(1-flip) for i in b)
        maps.append(tuple(pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs))
    @lru_cache(None)
    def table(w):
        return rung(table(w[:-1]),w[-1]) if w else base(kind)
    print("square control",kind,"base size",int(base(kind).sum()),flush=True)
    for dr in range(4):
        hist = Counter(min(tuple(m[h] for h in u) for m in maps)
                       for u in it.product(range(15),repeat=dr))
        stats = Counter()
        for u,m in hist.items():
            R = table(u) if dr<3 else rung(table(u[:-1]),u[-1])
            seen = np.bitwise_or.reduce(probe[R[S]],axis=0,initial=np.uint8(0))
            miss = np.flatnonzero(np.unpackbits(seen,bitorder='little')==0)
            stats['full'] += m*len(miss)
            if len(miss):
                ids = np.flatnonzero(R)
                for pi in miss:
                    if L[oriented(ids,perms[pi])].any():
                        continue
                    H = expanded(kind,u,perms[pi])
                    assert colour(H,4) is None
                    c = colour(H,len(H))
                    stats['empty'] += m
                    if c is not None:
                        assert all(c[x]!=c[y] for x,y in H.edges())
                        assert all(len({c[w] for w in H[v]})==2 for v in H)
                        print("HIT",kind,"right half",u,"perm",perms[pi],"edges",sorted(H.edges()),"colour",c,flush=True)
                        raise SystemExit
        total = 720*sum(hist.values())
        assert total==720*15**dr
        print("length",2+dr,"labelled",total,"right representatives",len(hist),
              "full checks",stats['full'],"four-empty and unrestricted-impossible",stats['empty'],flush=True)
    table.cache_clear()
```
