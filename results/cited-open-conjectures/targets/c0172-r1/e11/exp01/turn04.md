```python
import itertools as I
import time
from functools import lru_cache
from collections import Counter
import numpy as np

start = time.monotonic()

def canon(w):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in w)

def norm(w, e, n):
    walks = [v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w))]
    b = min(map(canon,walks))
    best = None
    for v in walks:
        if canon(v) != b:
            continue
        seen = list(dict.fromkeys(v))
        for tail in I.permutations(sorted(set(range(n))-set(seen))):
            q = {x:i for i,x in enumerate(seen+list(tail))}
            rec = tuple(sorted(tuple(sorted((q[x],q[y]))) for x,y in e))
            if best is None or rec < best:
                best = rec
    return b,best

def adj(e):
    a = [0]*8
    for x,y in e:
        a[x] |= 1<<y
        a[y] |= 1<<x
    return tuple(a)

def coregen():
    layer = {((0,1),((0,1),))}
    for n in range(2,8):
        layer = {norm(w[:i]+(x,n)+w[i:], e+((x,n),), n+1)
                 for w,e in layer for i,x in enumerate(w)}
    cores = set(layer)
    while layer:
        nxt = set()
        for w,e in layer:
            a = adj(e)
            deficit = sum(max(0,3-s.bit_count()) for s in a)
            for i in range(len(w)):
                v = w[i:]+w[:i]
                x,y,z = v[:3]
                if x!=z and not (a[x]>>z&1) and deficit-(a[x].bit_count()<3)-(a[z].bit_count()<3)>=6:
                    nxt.add(norm((x,)+v[2:], e+((x,z),), 8))
        layer = nxt-cores
        cores.update(layer)
    return sorted(cores)

def words(k,n):
    def rec(w,h):
        if len(w)==k:
            yield w
        else:
            for c in range(min(n,h+2)):
                yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

def mask(xs):
    s = 0
    for x in xs:
        s |= 1<<x
    return s

@lru_cache(24)
def patches(w,k,thin):
    out = set()
    for i in range(len(w)):
        b = w[i:]+w[:i]+(w[i],)
        masks = {}
        for x in range(len(b)):
            s = 0
            for y in range(x,len(b)):
                if s>>b[y]&1:
                    break
                s |= 1<<b[y]
                masks[x,y] = s
        for m in range(1,len(b)):
            if (m,len(b)-1) not in masks:
                continue
            def walk(x,prev):
                j = len(prev)
                if j==k-1:
                    if (x,m) in masks:
                        out.add(prev+(masks[x,m],))
                    return
                # A singleton strictly between positive runs is dispensable:
                # even without it its core neighbor has two terminals.
                for y in range(x+(thin and j!=0),m+1):
                    if (x,y) not in masks:
                        break
                    if thin and m-y < max(0,k-j-2):
                        continue
                    walk(y,prev+(masks[x,y],))
            walk(0,())
    return np.array(sorted(out),dtype=np.uint8).reshape(-1,k)

@lru_cache(None)
def tables(k):
    # We may add a cycle along the exterior disk boundary. It preserves
    # planarity and only strengthens the proper-color constraints.
    W = tuple(w for w in words(k,4) if all(w[i]!=w[i-1] for i in range(k)))
    idx = {w:i for i,w in enumerate(W)}
    E = np.array([[mask(c for j,c in enumerate(w) if y>>j&1) for w in W]
                  for y in range(1<<k)],dtype=np.uint8)
    quads = tuple(I.combinations(range(k),4))
    P = [(p,max(p)+1) for p in words(k,k) if
         not any(p[a]==p[c] and p[b]==p[d] and p[a]!=p[b] for a,b,c,d in quads)]
    K = []
    for w in W:
        splits = []
        for delta in (1,2,3):
            typ = [min(c,c^delta) for c in w]
            opts = set()
            for p,n in P:
                if len(set(zip(typ,p)))!=n or any(typ[i]==typ[i-1] and p[i]!=p[i-1] for i in range(k)):
                    continue
                opts.add(mask(idx[canon(tuple(c^(delta if z>>b&1 else 0) for c,b in zip(w,p)))]
                              for z in range(1<<n)))
            mins = []
            for o in sorted(opts,key=int.bit_count):
                if not any(s&o==s for s in mins):
                    mins.append(o)
            assert mins
            splits.append(mins)
        K.append(splits)
    return W,E,K

@lru_cache(None)
def peel(k,S):
    K = tables(k)[2]
    rounds = 0
    while True:
        t = S
        for j,splits in enumerate(K):
            if S>>j&1 and any(not any(o&S==o for o in opts) for opts in splits):
                t ^= 1<<j
        if t==S:
            return S,rounds
        S = t
        rounds += 1

@lru_cache(None)
def polygons(i,j):
    if j-i<2:
        return ((),)
    return tuple(((i,h,j),)+p+q for h in range(i+1,j)
                 for p in polygons(i,h) for q in polygons(h,j))

def exteriors(k,W):
    out = {}
    for F in polygons(0,k-1):
        R = mask(i for i,w in enumerate(W) if all(len({w[a],w[b],w[c]})==3 for a,b,c in F))
        assert R and peel(k,R)[0]==R
        out.setdefault(R,F)
    return out

ids = np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
pc = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)

@lru_cache(None)
def internal(s):
    if not s:
        return np.zeros(65536,np.uint8)
    bit = s&-s
    return internal(s-bit)|bits[bit.bit_length()-1]

@lru_cache(None)
def tests(s):
    ext = np.arange(16,dtype=np.uint8)
    M = pc[internal(s)[None,:]|ext[:,None]]>=3
    packed = np.packbits(M,axis=1,bitorder="little")
    assert packed.shape==(16,8192)
    tab = packed.view("<u8")
    return (s.bit_count()+pc[:16]>=3,tab[:,0].copy(),tab[:,1:16].copy(),
            tuple(int.from_bytes(x.tobytes(),"little") for x in packed))

def badbatch(a,T,E):
    shape = (len(T),E.shape[1])
    poss = np.ones(shape,dtype=bool)
    quick = np.full(shape,np.iinfo(np.uint64).max,dtype=np.uint64)
    A = [tests(s) for s in a]
    for i,(ok,q,_,_) in enumerate(A):
        ex = E[T[:,i]]
        poss &= ok[ex]
        quick &= q[ex]
    bad = ~poss
    rr,jj = np.nonzero(poss & (quick==0))
    if len(rr):
        mid = np.full((len(rr),15),np.iinfo(np.uint64).max,dtype=np.uint64)
        for i,(_,_,v,_) in enumerate(A):
            mid &= v[E[T[rr,i],jj]]
        left = ~np.any(mid,axis=1)
        for r,j in zip(rr[left],jj[left]):
            big = -1
            for i,(_,_,_,v) in enumerate(A):
                big &= v[E[T[r,i],j]]
                if not big:
                    bad[r,j] = True
                    break
    return np.packbits(bad,axis=1,bitorder="little")

cores = coregen()
assert len(cores)==359
print("core records",len(cores),flush=True)
for k,thin in ((5,False),(6,False),(7,True)):
    W,E,K = tables(k)
    exts = exteriors(k,W)
    freq = Counter()
    example = {}
    represented = 0
    last = -1
    for ci,(w,e) in enumerate(cores):
        a = adj(e)
        P = patches(w,k,thin)
        T = np.zeros((len(P),8),dtype=np.uint8)
        for j in range(k):
            T |= (((P[:,j,None]>>np.arange(8,dtype=np.uint8))&1)<<j)
        d = pc[T]+np.array([s.bit_count() for s in a],dtype=np.uint8)
        keep = (d>=3).all(axis=1)
        if thin:
            for j in (0,k-1):
                single = pc[P[:,j]]==1
                needed = (((T>>j)&1).astype(bool) & (d==3)).any(axis=1)
                keep &= ~single | needed
        T,P = T[keep],P[keep]
        represented += bool(len(P))
        for lo in range(0,len(T),512):
            B = badbatch(a,T[lo:lo+512],E)
            rows = B.view(np.dtype((np.void,B.shape[1]))).ravel()
            uniq,indices,counts = np.unique(rows,return_index=True,return_counts=True)
            for u,ix,N in zip(uniq,indices,counts):
                b = int.from_bytes(u.tobytes(),"little")
                freq[b] += int(N)
                if b and b not in example:
                    example[b] = (ci,w,e,tuple(map(int,P[lo+ix])))
        last = ci
        if time.monotonic()-start>247:
            break
    H = Counter()
    hist = Counter()
    survivor = {}
    for b,N in freq.items():
        g,r = peel(k,b)
        H["records"] += N
        H["with_bad"] += N*bool(b)
        H["shrank"] += N*(b!=g)
        H["surviving"] += N*bool(g)
        hist[(r,bool(g))] += N
        if g:
            survivor.setdefault(g,example[b])
    print("k",k,"thin",thin,"last core index",last,"represented",represented,
          "proper row orbits",len(W),"distinct bad sets",len(freq),
          "max bad orbits",max((b.bit_count() for b in freq),default=0),
          "counts",dict(H),"rounds/survives",sorted(hist.items()),
          "distinct fixed points other than empty",len(survivor),
          "polygon exterior relations",len(exts),"seconds",round(time.monotonic()-start,1),flush=True)
    for g,obj in list(survivor.items())[:3]:
        print("survivor",["".join(map(str,w)) for i,w in enumerate(W) if g>>i&1],
              "core index, walk, edges, terminal masks",obj,flush=True)
    hits = [(g,R) for g in survivor for R in exts if R&g==R]
    print("contained polygon relations (fixed point,relation) count",len(hits),flush=True)
    if hits:
        g,R = hits[0]
        print("RECONSTRUCT",survivor[g],"exterior marked triangles on terminal indices",exts[R],flush=True)
        break
    if last!=len(cores)-1 or time.monotonic()-start>239:
        break
    patches.cache_clear()
```
