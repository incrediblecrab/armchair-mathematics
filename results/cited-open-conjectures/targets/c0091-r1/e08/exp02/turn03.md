```python
import itertools as it
import numpy as np
from functools import lru_cache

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
def trans(pair):
    i,j = pair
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

def rung(T,p):
    s,d = trans(p)
    U = np.zeros(N,bool)
    U[d[T[s]]] = True
    return U

kinds = ('P','K02','K23')
B = [base(k) for k in kinds]
assert [int(t.sum()) for t in B] == [4508,20856,22279]

# A core is only a sufficient four-colour certificate, not a retained
# representative or a claim that the discarded states are infeasible.
# C[d,p] is contained in EVERY table at depth d ending in pair p.
C = {}
for d in range(1,4):
    for p in pairs:
        ins = B if d==1 else [C[d-1,q] for q in pairs]
        C[d,p] = np.logical_and.reduce([rung(T,p) for T in ins])
    print("depth",d,"15 guaranteed core sizes",[int(C[d,p].sum()) for p in pairs],flush=True)

# For lengths 2,3,4,5 split the word as 1+1, 2+1, 2+2, 3+2.
# Right prefix is grown from its shore, in reverse word order.
# First try a deterministic subset of the right core; if it misses,
# use the entire core before recording an inconclusive group.
rng = np.random.default_rng(413)
left = np.array([C[d,p] for d in (1,2,3) for p in pairs])
for dr,depths in [(1,(1,2)),(2,(2,3))]:
    L = np.concatenate([left[(d-1)*15:d*15] for d in depths])
    incon = np.zeros((len(depths),15,15),np.int32)
    probed = 0
    for j,q in enumerate(pairs):
        ids = np.flatnonzero(C[dr,q])
        rng.shuffle(ids)
        r = raw[ids]
        digits = [(((r>>(4*i))&3)<<2) | ((r>>(4*i+2))&3) for i in I]
        sample = [v[:384] for v in digits]
        def orient(a,perm):
            t = a[perm[0]].copy()
            for h in range(1,6):
                t |= a[perm[h]] << (4*h)
            return lut[t]
        for perm in perms:
            test = orient(sample,perm)
            bad = np.flatnonzero(~L[:,test].any(axis=1))
            if bad.size and len(ids)>len(test):
                probed += 1
                test = orient(digits,perm)
                bad = bad[~L[np.ix_(bad,test)].any(axis=1)]
            for h in bad:
                incon[h//15,h%15,j] += 1
    for i,dl in enumerate(depths):
        failures = int(incon[i].sum())
        hist = [(pairs[x],pairs[y],int(incon[i,x,y])) for x,y in zip(*np.nonzero(incon[i]))]
        mult = 9*15**(dl+dr-2)
        print("length",dl+dr,"closure groups",15**2*720,
              "inconclusive groups",failures,"individual labeled closures certified",
              (15**2*720-failures)*mult,"total",720*9*15**(dl+dr),
              "first inconclusive pair classes",hist[:5],flush=True)
```
