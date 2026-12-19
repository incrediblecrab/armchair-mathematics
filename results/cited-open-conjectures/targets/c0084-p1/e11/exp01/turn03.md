```python
import numpy as np
from collections import Counter, defaultdict
from functools import lru_cache

abc = "abcd"
adj = ((1,2,3),(0,2,3),(0,1),(0,1))
def step(A,s):
    B = A.copy()
    for j in adj[s]:
        B[:,j] += A[:,s]
    B[:,s] = -A[:,s]
    return B

def keys(A):
    assert np.abs(A).max(initial=0) < 32768
    return np.ascontiguousarray(A, dtype=np.int16).view(np.uint64).ravel()

V = [np.ones((1,4),np.int32)]
off = [0,1]
ps = [np.array([-1],np.int32)]
ss = [np.array([4],np.uint8)]
for k in range(1,19):
    prev = V[-1]
    chunks, par, end = [], [], []
    for s in range(4):
        ii = np.flatnonzero(prev[:,s]>0)
        B = step(prev[ii],s)
        keep = (B[:,:s]>0).all(axis=1)
        chunks.append(B[keep])
        par.append((ii[keep]+off[-2]).astype(np.int32))
        end.append(np.full(keep.sum(),s,np.uint8))
    V.append(np.concatenate(chunks))
    ps.append(np.concatenate(par))
    ss.append(np.concatenate(end))
    off.append(off[-1]+len(V[-1]))
N = off[-1]
R = np.full((N,4),-1,np.int32)
for k in range(1,19):
    pk = keys(V[k-1])
    order = np.argsort(pk)
    ordered = pk[order]
    for s in range(4):
        i = np.flatnonzero(V[k][:,s]<0)
        t = keys(step(V[k][i],s))
        j = np.searchsorted(ordered,t)
        assert np.array_equal(ordered[j],t)
        lo, hi = off[k-1]+order[j], off[k]+i
        R[lo,s], R[hi,s] = hi, lo
P, S = np.concatenate(ps), np.concatenate(ss)
M = np.concatenate([(A[:,2:]<0).all(axis=1) for A in V])
L = np.repeat(np.arange(19,dtype=np.uint8),np.diff(off))
del V, ps, ss
D = [np.empty((1,0),np.int32)]
for k in range(1,19):
    p,s = P[off[k]:off[k+1]], S[off[k]:off[k+1]]
    d = np.column_stack((p,R[D[-1][p-off[k-1]],s[:,None]]))
    assert np.all(d>=0) and np.all(L[d]<k)
    D.append(d)

@lru_cache(None)
def word(v):
    return word(int(P[v])) + abc[S[v]] if v else ""

@lru_cache(None)
def elt(w):
    if not w:
        return 0
    v = int(R[elt(w[:-1]),abc.index(w[-1])])
    assert v >= 0
    return v

trans = [str.maketrans(abc,a+b) for a in ("ab","ba") for b in ("cd","dc")]
@lru_cache(None)
def orb(v):
    return tuple(elt(word(v).translate(t)) for t in trans)

def canon(t):
    return min(zip(*(orb(v) for v in t)))

def ideal(v):
    a = np.array([0],np.int32)
    for c in word(v):
        a = np.union1d(a,R[a,abc.index(c)])
    return a

@lru_cache(None)
def le(v,w):
    while w and v and L[v] <= L[w]:
        s = S[w]
        if 0 <= R[v,s] < v:
            v = int(R[v,s])
        w = int(P[w])
    return not v

@lru_cache(None)
def maximum(p):
    for s in (2,3):
        if R[p,s] > p:
            p = int(R[p,s])
    assert M[p]
    return p

def down(v):
    return D[L[v]][v-off[L[v]]]

def ball(A):
    mark = np.zeros(N,bool)
    mark[list(A)] = True
    b = set(A)
    for k in range(1,19):
        ix = slice(off[k],off[k+1])
        d = D[k]
        if mark[ix].any():
            u = d[mark[ix]].ravel()
            b.update(u[M[u] & (L[u]==k-1)].tolist())
        if mark[off[k-1]:off[k]].any():
            hit = M[ix] & np.any(mark[d] & (L[d]==k-1),axis=1)
            b.update((off[k]+np.flatnonzero(hit)).tolist())
    return b

B = ball(ball(set(orb(elt("abc"*4+"d")))))
assert len(B)==528
deg = np.zeros(N,np.int32)
counts, seeds = Counter(), defaultdict(set)
for w in B:
    I = ideal(w)
    k = int(L[w])
    deg[I] = L[I]
    for j in range(1,k+1):
        vv = I[(I>=off[j]) & (I<off[j+1])]
        np.add.at(deg,D[j][vv-off[j]].ravel(),1)
    assert deg[I].min() >= k and deg[w] == k
    pos = I[deg[I]>k]
    ee, ie = defaultdict(list), defaultdict(list)
    for v0 in pos:
        v = int(v0)
        d = down(v)
        for x0 in d[M[d] & (deg[d]==k)]:
            (ee if M[v] else ie)[int(x0)].append(v)
    for x, yy in ee.items():
        if min(int(L[y])-int(L[x]) for y in yy)==1:
            continue
        counts["need jump"] += 1
        if len(yy)!=1:
            continue
        counts["unique"] += 1
        y, = yy
        nbs = set(ie[x])
        for p0 in pos:
            p = int(p0)
            m = maximum(p)
            if le(y,m) or not le(x,p):
                continue
            t = (x,p,m,y)
            seeds["any"].add(t)
            if M[p]:
                seeds["max"].add(t)
            if p in nbs:
                seeds["neighbor"].add(t)
                if L[p]==L[x]+1:
                    seeds["cover"].add(t)
print("control:",dict(counts),flush=True)

# Compare orbit counts and pre-defect top counts with the logged 22 seeds
# and 374306 trials. The filters m<=U and y<=U are inclusive.
query = sorted({v for st in seeds.values() for x,p,m,y in st for v in (m,y)})
maxima = np.flatnonzero(M)
above = {}
for start in range(0,len(query),32):
    batch = query[start:start+32]
    flags = np.zeros(N,np.uint32)
    flags[batch] = np.left_shift(np.uint32(1),np.arange(len(batch),dtype=np.uint32))
    for k in range(1,19):
        for i in range(off[k],off[k+1],16000):
            j = min(i+16000,off[k+1])
            flags[i:j] |= np.bitwise_or.reduce(flags[D[k][i-off[k]:j-off[k]]],axis=1)
    f = flags[maxima]
    for i,v in enumerate(batch):
        above[v] = ((f>>i)&1).astype(bool)

@lru_cache(None)
def trials(m,y):
    return int(np.count_nonzero(above[m] & ~above[y]))

primary = tuple(map(elt,("bcacd","bcacbd","bcacbdc","cacbcacd")))
assert trials(primary[2],primary[3])==14546
for tag,st in sorted(seeds.items()):
    co = sorted({canon(t) for t in st})
    triples = sorted({canon((x,m,y)) for x,p,m,y in st})
    print(tag,"raw, tuple orbits, triple orbits:",len(st),len(co),len(triples),
          "trials (tuple, triple):",sum(trials(m,y) for x,p,m,y in co),
          sum(trials(m,y) for x,m,y in triples),
          "contains primary:",primary in st,flush=True)
    if tag=="cover" or len(co)==22:
        for x,p,m,y in co:
            print("seed",*map(word,(x,p,m,y)),trials(m,y))
```
