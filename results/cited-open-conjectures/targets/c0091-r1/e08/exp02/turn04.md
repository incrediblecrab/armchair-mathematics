```python
import itertools as it
from collections import Counter
from functools import lru_cache
import numpy as np
import networkx as nx

I = tuple(range(6))
pairs = tuple(it.combinations(I, 2))
perms = tuple(it.permutations(I))
kinds = ('P', 'K02', 'K23')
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

raw = np.sort(raw[raw <= recol(raw, (0,1,3,2))])
N = len(raw)
assert N == 124432
lut = np.full(1 << 24, -1, np.int32)
for p in it.permutations(range(4)):
    lut[recol(raw,p)] = np.arange(N, dtype=np.int32)

def shore(kind):
    if kind == 'P':
        n,h = 5,0
        e = [(i,(i+1)%5) for i in range(5)]
        ports = list(range(5))
    else:
        n,h = 9,(8 if kind == 'K23' else 4)
        e = [(0,1)]
        for x,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
            e += [(a,x),(x,b)]
        ports = list(range(4,9))
    return n+3,e+[(h,n),(n,n+1),(n+1,n+2),(n+2,n)],tuple([v for v in ports if v!=h]+[n+1,n+2]),(n,n+1,n+2)

def base(kind):
    n,e,ports,tri = shore(kind)
    adj = [[] for _ in range(n)]
    for v,w in e:
        adj[v].append(w)
        adj[w].append(v)
    c = [-1]*n
    for v,z in zip(tri,range(3)):
        c[v] = z
    out = np.zeros(N,bool)
    def dfs():
        if -1 not in c:
            r = np.zeros(1,np.uint32)
            for i,v in enumerate(ports):
                b,d = (c[w] for w in adj[v])
                ext = [z for z in range(4) if z!=c[v] and len({b,d,z})==2]
                r = np.concatenate([r | np.uint32((4*c[v]+z) << (4*i)) for z in ext])
            out[lut[r]] = True
            return
        v = max((u for u in range(n) if c[u]<0),key=lambda u:(sum(c[w]>=0 for w in adj[u]),len(adj[u]),-u))
        for z in range(4):
            if any(c[w]==z for w in adj[v]):
                continue
            c[v]=z
            if all(len(adj[w])<3 or any(c[t]<0 for t in adj[w]) or len({c[t] for t in adj[w]})==2 for w in adj[v]):
                dfs()
            c[v]=-1
    dfs()
    return out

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

@lru_cache(None)
def small(g,w):
    return rung(small(g,w[:-1]),w[-1]) if w else base(g)

assert [int(small(g,()).sum()) for g in kinds] == [4508,20856,22279]

# Exact half-word equivalences: shore automorphisms and swaps of adjacent
# disjoint rungs. Each transformation induces a bijection on middle gluings.
@lru_cache(None)
def comm(w):
    opts = [w]
    for i in range(len(w)-1):
        a,b = w[i:i+2]
        if a>b and set(pairs[a]).isdisjoint(pairs[b]):
            opts.append(comm(w[:i]+(b,a)+w[i+2:]))
    return min(opts)

groups = {}
for g in kinds:
    n,e,P,_ = shore(g)
    G = nx.Graph(e)
    aut = {tuple(P.index(f[v]) for v in P)
           for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
    maps = [tuple(pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs) for p in aut]
    for d in (1,2,3):
        hist = Counter()
        for w in it.product(range(15),repeat=d):
            key = min(comm(tuple(m[h] for h in w)) for m in maps)
            hist[key] += 1
        assert sum(hist.values()) == 15**d
        groups[g,d] = hist
    print(g,"port automorphisms",len(aut),"half-word representatives",
          [len(groups[g,d]) for d in (1,2,3)],flush=True)

def oriented_ids(ids,p):
    r = raw[ids]
    t = np.zeros_like(r)
    for i,j in enumerate(p):
        d = (r>>(4*j))&15
        t |= (((d&3)<<2)|(d>>2)) << (4*i)
    return lut[t]

# Each successful probe is an actual compatible orbit. Misses go to the
# full tables; no negative conclusion is drawn from the probe subset.
S = np.random.default_rng(413).choice(N,4096,replace=False)
ori = np.stack([oriented_ids(S,p) for p in perms],axis=1)
assert ori.min() >= 0
left,packed = {},{}
for dl in (1,2):
    A = [(g,w,m,small(g,w)) for g in kinds for w,m in groups[g,dl].items()]
    left[dl] = A
    M = np.empty((len(S),len(A),90),np.uint8)
    for j,(_,_,_,T) in enumerate(A):
        M[:,j] = np.packbits(T[ori],axis=1,bitorder='little')
    packed[dl] = M.reshape(len(S),-1)
del ori

def check(dl,R):
    M = packed[dl]
    probes = np.flatnonzero(R[S])
    seen = np.zeros(M.shape[1],np.uint8)
    cols = np.arange(M.shape[1])
    for start in range(0,len(probes),48):
        ix = probes[start:start+48]
        seen[cols] |= np.bitwise_or.reduce(M[np.ix_(ix,cols)],axis=0)
        cols = cols[seen[cols]!=255]
        if not len(cols):
            break
    misses = []
    for c in cols:
        for b in range(8):
            if not (int(seen[c]) & (1<<b)):
                misses.append((int(c)//90,8*(int(c)%90)+b))
    return misses

stats = {d:Counter() for d in (2,3,4,5)}
for dr in (1,2,3):
    for g in kinds:
        for w,m in groups[g,dr].items():
            R = small(g,w) if dr<=2 else rung(small(g,w[:-1]),w[-1])
            for dl in ((1,2) if dr==1 else (2,)):
                D = dl+dr
                misses = check(dl,R)
                s = stats[D]
                s['closures'] += 3*15**dl*720*m
                if misses:
                    full = np.flatnonzero(R)
                    oriented = {}
                    for j,pi in misses:
                        h,u,n,L = left[dl][j]
                        s['full checks, labelled'] += n*m
                        if pi not in oriented:
                            oriented[pi] = oriented_ids(full,perms[pi])
                        if not L[oriented[pi]].any():
                            if s['empty'] < 10:
                                print("EMPTY four-table join",h,tuple(pairs[t] for t in u),
                                      g,tuple(pairs[t] for t in w),perms[pi],flush=True)
                            s['empty'] += n*m
        print("finished right half",dr,g,flush=True)
    for d in ((2,3) if dr==1 else (dr+2,)):
        assert stats[d]['closures'] == 9*720*15**d
        print("length",d,"labelled closures",stats[d]['closures'],
              "needing full intersection",stats[d]['full checks, labelled'],
              "empty four-intersections",stats[d]['empty'],flush=True)
```
