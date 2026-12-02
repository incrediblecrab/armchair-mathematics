```python
import itertools as I
from functools import lru_cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)
def norm(w,e,n):
    V = [v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w))]
    b = min(map(canon,V))
    best = None
    for v in V:
        if canon(v)!=b: continue
        seen = list(dict.fromkeys(v))
        for tail in I.permutations(sorted(set(range(n))-set(seen))):
            q = {x:i for i,x in enumerate(seen+list(tail))}
            rec = tuple(sorted(tuple(sorted((q[x],q[y]))) for x,y in e))
            if best is None or rec<best: best = rec
    return b,best
def adj(e):
    a = [0]*8
    for x,y in e:
        a[x] |= 1<<y
        a[y] |= 1<<x
    return tuple(a)
def coregen():
    L = {((0,1),((0,1),))}
    for n in range(2,8):
        L = {norm(w[:i]+(x,n)+w[i:],e+((x,n),),n+1)
             for w,e in L for i,x in enumerate(w)}
    C = set(L)
    while L:
        N = set()
        for w,e in L:
            a = adj(e)
            D = sum(max(0,3-s.bit_count()) for s in a)
            for i in range(len(w)):
                v = w[i:]+w[:i]
                x,y,z = v[:3]
                if x!=z and not (a[x]>>z&1) and D-(a[x].bit_count()<3)-(a[z].bit_count()<3)>=6:
                    N.add(norm((x,)+v[2:],e+((x,z),),8))
        L = N-C
        C.update(L)
    return sorted(C)
def words(k,n):
    def rec(w,h):
        if len(w)==k: yield w; return
        for c in range(min(n,h+2)):
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)
def mask(xs):
    a = 0
    for x in xs: a |= 1<<x
    return a
@lru_cache(40)
def patches(w,k,thin):
    out = set()
    for i in range(len(w)):
        b = w[i:]+w[:i]+(w[i],)
        masks = {}
        for x in range(len(b)):
            s = 0
            for y in range(x,len(b)):
                if s>>b[y]&1: break
                s |= 1<<b[y]; masks[x,y] = s
        for m in range(1,len(b)):
            if (m,len(b)-1) not in masks: continue
            def walk(x,prev):
                j = len(prev)
                if j==k-1:
                    if (x,m) in masks: out.add(prev+(masks[x,m],))
                    return
                for y in range(x+int(thin and j!=0),m+1):
                    if (x,y) not in masks or (thin and m-y<k-j-2): break
                    walk(y,prev+(masks[x,y],))
            walk(0,())
    return np.array(sorted(out),dtype=np.uint8).reshape(-1,k)

@lru_cache(None)
def tables(k):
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
                if not any(s&o==s for s in mins): mins.append(o)
            splits.append(mins)
        K.append(splits)
    return W,E,K
@lru_cache(None)
def peel(k,S):
    K = tables(k)[2]
    while True:
        t = S
        for j,splits in enumerate(K):
            if S>>j&1 and any(not any(o&S==o for o in opts) for opts in splits):
                t ^= 1<<j
        if t==S: return S
        S = t
@lru_cache(None)
def polygons(vertices):
    if len(vertices)<=2: return ((),)
    return tuple(((vertices[0],x,vertices[-1]),)+p+q
                 for i,x in enumerate(vertices[1:-1],1)
                 for p in polygons(vertices[:i+1]) for q in polygons(vertices[i:]))
def disks(k,W):
    # Mark every triangle. Unmarking triangles can only enlarge the relation;
    # if any selection hits, the same disk fully marked hits as well.
    def gen():
        yield from polygons(tuple(range(k)))
        for n in range(3,k+1):
            for A in I.combinations(range(k),n):
                gaps = [tuple(j%k for j in range(a,b+1))
                        for a,b in zip(A,A[1:]+(A[0]+k,))]
                star = tuple((g[0],g[-1],k) for g in gaps)
                for sides in I.product(*(polygons(g) for g in gaps)):
                    yield star+sum(sides,())
    out = {}
    count = Counter()
    for F in gen():
        es = {tuple(sorted(e)) for f in F for e in I.combinations(f,2)}
        T = [(a,b) for a,b in es if b!=k]
        A = [a for a,b in es if b==k]
        R = mask(i for i,w in enumerate(W)
                 if all(w[a]!=w[b] for a,b in T) and len({w[a] for a in A})<4)
        assert R and peel(k,R)==R
        out.setdefault(R,F)
        count[int(bool(A))] += 1
    return out,dict(count)

pc = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
ids = np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
@lru_cache(None)
def internal(s):
    if not s: return np.zeros(65536,np.uint8)
    bit = s&-s
    return internal(s-bit)|bits[bit.bit_length()-1]
@lru_cache(None)
def tests(s):
    M = pc[internal(s)[None,:]|np.arange(16,dtype=np.uint8)[:,None]]>=3
    packed = np.packbits(M,axis=1,bitorder="little")
    tab = packed.view("<u8")
    return (s.bit_count()+pc[:16]>=3,tab[:,0].copy(),tab[:,1:16].copy(),
            tuple(int.from_bytes(x.tobytes(),"little") for x in packed))
def badbatch(A,T,E):
    shape = (len(T),E.shape[1])
    poss = np.ones(shape,dtype=bool)
    quick = np.full(shape,np.iinfo(np.uint64).max,dtype=np.uint64)
    for i,(ok,q,_,_) in enumerate(A):
        ex = E[T[:,i]]
        poss &= ok[ex]
        quick &= q[ex]
    bad = ~poss
    rr,jj = np.nonzero(poss & (quick==0))
    if len(rr):
        mid = np.full((len(rr),15),np.iinfo(np.uint64).max,dtype=np.uint64)
        for i,(_,_,v,_) in enumerate(A): mid &= v[E[T[rr,i],jj]]
        left = ~np.any(mid,axis=1)
        for r,j in zip(rr[left],jj[left]):
            big = -1
            for i,(_,_,_,v) in enumerate(A):
                big &= v[E[T[r,i],j]]
                if not big: bad[r,j]=True; break
    return np.packbits(bad,axis=1,bitorder="little")

cores = coregen()
assert len(cores)==359
for k,thin in ((5,False),(6,False),(7,True)):
    W,E,K = tables(k)
    exts,nex = disks(k,W)
    wheel = mask(i for i,w in enumerate(W) if max(w)<3)
    assert wheel in exts
    freq = Counter()
    ex = {}
    for ci,(w,e) in enumerate(cores):
        a = adj(e)
        A = [tests(s) for s in a]
        P = patches(w,k,thin)
        T = np.zeros((len(P),8),dtype=np.uint8)
        for j in range(k):
            T |= (((P[:,j,None]>>np.arange(8,dtype=np.uint8))&1)<<j)
        d = pc[T]+np.array([s.bit_count() for s in a],dtype=np.uint8)
        keep = (d>=3).all(axis=1)
        if thin:
            for j in (0,k-1):
                keep &= (pc[P[:,j]]!=1) | ((((T>>j)&1)!=0)&(d==3)).any(axis=1)
        T,P = T[keep],P[keep]
        for lo in range(0,len(T),512):
            B = badbatch(A,T[lo:lo+512],E)
            u,ii,nn = np.unique(B.view(np.dtype((np.void,B.shape[1]))).ravel(),
                                return_index=True,return_counts=True)
            for z,i,n in zip(u,ii,nn):
                b = int.from_bytes(z.tobytes(),"little")
                freq[b] += int(n)
                if b and b not in ex: ex[b]=(ci,w,e,tuple(map(int,P[lo+i])))
    surv = Counter()
    examples = {}
    stats = Counter()
    for b,n in freq.items():
        g = peel(k,b)
        if g: surv[g]+=n; examples.setdefault(g,ex[b])
        if b&wheel: stats["raw bad intersects wheel"]+=n
        if g&wheel: stats["fixed intersects wheel"]+=n
    # In the opposite hemisphere a cap R disjoint from g excludes *every*
    # planar exterior with relation contained in g: their union is planar
    # and FCT gives a common terminal row. This is not a Kempe swap with
    # artificially constrained colors: only the entire fixed set is tested.
    remaining = {}
    hits = []
    for g,n in surv.items():
        if all(g&R for R in exts):
            remaining[g]=n
        for R in exts:
            if R&g==R: hits.append((g,R))
    print("k, thin",k,thin,"patches",sum(freq.values()),"survivor records/sets",sum(surv.values()),len(surv),
          "exterior disks by interior count",nex,"relations",len(exts),
          "wheel rows",wheel.bit_count(),"wheel tests",dict(stats),
          "no disjoint cap records/sets",sum(remaining.values()),len(remaining),
          "contained actual exterior relations",len(hits),"seconds",round(time.monotonic()-start,1),flush=True)
    for g,n in list(remaining.items())[:2]:
        print("not separated",n,"hex row mask",hex(g),"example",examples[g],flush=True)
    if hits:
        g,R=hits[0]
        print("hit",examples[g],"exterior marked faces",exts[R],flush=True)
        break
    patches.cache_clear()
```
