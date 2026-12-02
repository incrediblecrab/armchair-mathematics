```python
import itertools as I
from collections import Counter
from functools import lru_cache as cache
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
cores = sorted(C)

@cache(64)
def patches(w,k):
    out = set()
    n = len(w)
    for i in range(n):
        b = w[i:]+w[:i]+(w[i],)
        masks = {}
        for x in range(n+1):
            s = 0
            for y in range(x,n+1):
                bit = 1<<b[y]
                if bit&s: break
                s |= bit
                masks[x,y] = s
        for m in range(k-2,n+1):
            if (m,n) not in masks: continue
            def walk(x,p):
                j = len(p)
                if j==k-1:
                    if (x,m) in masks: out.add(p+(masks[x,m],))
                    return
                for y in range(x+int(j!=0),m-(k-j-2)+1):
                    if (x,y) not in masks: break
                    walk(y,p+(masks[x,y],))
            walk(0,())
    return np.array(sorted(out),dtype=np.uint8).reshape(-1,k)

def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def mask(xs):
    a = 0
    for x in xs: a |= 1<<x
    return a

pc = np.array([i.bit_count() for i in range(256)],np.uint8)
sh = np.arange(8,dtype=np.uint8)
ids = np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
@cache(None)
def inside(s):
    if not s: return np.zeros(65536,np.uint8)
    b = s&-s
    return inside(s-b)|bits[b.bit_length()-1]
@cache(None)
def tests(s):
    Q = np.packbits(pc[inside(s)[None,:]|np.arange(16,dtype=np.uint8)[:,None]]>=3,
                    axis=1,bitorder="little")
    M = Q.view("<u8")
    return (s.bit_count()+pc[:16]>=3,M[:,0].copy(),M[:,1:16].copy(),
            tuple(int.from_bytes(x.tobytes(),"little") for x in Q))

def badbatch(A,T,E):
    shape = len(T),E.shape[1]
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
        for i,(_,_,v,_) in enumerate(A):
            mid &= v[E[T[rr,i],jj]]
        left = ~np.any(mid,axis=1)
        for r,j in zip(rr[left],jj[left]):
            S = -1
            for i,(_,_,_,v) in enumerate(A):
                S &= v[E[T[r,i],j]]
                if not S:
                    bad[r,j] = True
                    break
    return np.packbits(bad,axis=1,bitorder="little")

@cache(None)
def disks(t,n):
    if t==2: return ((),) if not n else ()
    out = []
    for h in range(1,t-1):
        for i in range(n+1):
            L,R = disks(h+1,i),disks(t-h,n-i)
            if not L or not R: continue
            A = [tuple(tuple(x if x<=h else x+t-h-1 for x in f) for f in F) for F in L]
            B = [tuple(tuple(x+h if x<t-h else x+h+i for x in f) for f in F) for F in R]
            out.extend(((0,h,t-1),)+p+q for p in A for q in B)
    if n:
        for F in disks(t+1,n-1):
            if not any(0 in f and t-1 in f for f in F):
                out.append(((0,t-1,t),)+F)
    return tuple(out)

def words(k,n):
    def rec(w,h):
        if len(w)==k: yield w; return
        for c in range(min(n,h+2)):
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

for k in (5,6,7):
    W = tuple(w for w in words(k,4) if all(w[j-1]!=w[j] for j in range(k)))
    idx = {w:i for i,w in enumerate(W)}
    full = (1<<len(W))-1
    V = np.array(W,np.uint8).T
    E = np.zeros((1<<k,len(W)),np.uint8)
    for j in range(k):
        E[1<<j:2<<j] = E[:1<<j] | (1<<V[j])
    freq,ex = Counter(),{}
    for ci,(w,e) in enumerate(cores):
        a = adj(e)
        P = patches(w,k)
        T = np.zeros((len(P),8),dtype=np.uint8)
        for j in range(k):
            T |= (((P[:,j,None]>>sh)&1)<<j)
        d = pc[T]+np.array([s.bit_count() for s in a],np.uint8)
        keep = (d>=3).all(axis=1)
        for j in (0,k-1):
            keep &= (pc[P[:,j]]!=1) | ((((T>>j)&1)!=0)&(d==3)).any(axis=1)
        T,P = T[keep],P[keep]
        A = [tests(s) for s in a]
        for lo in range(0,len(T),512):
            B = badbatch(A,T[lo:lo+512],E)
            u,ii,nn = np.unique(B.view(np.dtype((np.void,B.shape[1]))).ravel(),
                                return_index=True,return_counts=True)
            for z,i,n in zip(u,ii,nn):
                b = int.from_bytes(z.tobytes(),"little")
                freq[b] += int(n)
                ex.setdefault(b,(ci,tuple(map(int,P[lo+i]))))
    patches.cache_clear()
    assert sum(freq.values())=={5:196319,6:420174,7:616009}[k]

    parts = [p for p in words(k,k) if not any(p[a]==p[c] and p[b]==p[d] and p[a]!=p[b]
                                   for a,b,c,d in I.combinations(range(k),4))]
    K = []
    for w in W:
        splits = []
        for delta in (1,2,3):
            typ = [min(c,c^delta) for c in w]
            opts = set()
            for p in parts:
                n = max(p)+1
                if len(set(zip(typ,p)))!=n or any(typ[i]==typ[i-1] and p[i]!=p[i-1] for i in range(k)):
                    continue
                opts.add(mask(idx[canon(tuple(c^(delta if z>>b&1 else 0) for c,b in zip(w,p)))]
                              for z in range(1<<n)))
            mins = []
            for o in sorted(opts,key=int.bit_count):
                if not any(s&o==s for s in mins): mins.append(o)
            splits.append(mins)
        K.append(splits)

    @cache(None)
    def peel(S):
        t = S
        for i,splits in enumerate(K):
            if S>>i&1 and any(not any(o&S==o for o in options) for options in splits):
                t ^= 1<<i
        return S if t==S else peel(t)

    neq = {(a,b):bitset(V[a]!=V[b]) for a,b in I.combinations(range(k),2)}
    allow = [[bitset((E[s]&1<<c)==0) for c in range(4)] for s in range(1<<k)]
    @cache(None)
    def inner(U,H):
        S = 0
        for colors in I.product(range(4),repeat=len(U)):
            if any(colors[a]==colors[b] for a,b in H): continue
            r = full
            for u,c in zip(U,colors): r &= allow[u][c]
            S |= r
        return S
    caps = {}
    for n in range(4):
        for F in disks(k,n):
            U,H,r = [0]*n,set(),full
            for f in F:
                for x,y in I.combinations(sorted(f),2):
                    if y<k: r &= neq[x,y]
                    elif x<k: U[y-k] |= 1<<x
                    else: H.add((x-k,y-k))
            R = r & inner(tuple(U),tuple(sorted(H)))
            assert R
            caps.setdefault(R,(n,F))
    assert all(peel(R)==R for R in caps)
    stages = Counter()
    special = {}
    for b,n in freq.items():
        g = peel(b)
        direct = min((m for R,(m,F) in caps.items() if not R&b),default=4)
        after = min((m for R,(m,F) in caps.items() if not R&g),default=4)
        cert = "direct cap" if direct<4 else "empty peel" if not g else "cap after peeling"
        stages[cert,direct if direct<4 else after] += n
        assert after<4
        if direct==4:
            # If even the GOOD rows have empty fixed point, NO planar cap
            # of any size can be a universal sufficient inequality gadget.
            h = peel(full^b)
            what = (bool(g),bool(h))
            if what not in special:
                ci,p = ex[b]
                R,(m,F) = next((R,v) for R,v in caps.items() if not R&g and v[0]==after)
                special[what]=(cores[ci],p,hex(b),hex(g),hex(h),F,hex(R))
            stages["no direct <=3; bad/GOOD peel nonempty",what] += n
    print("terminals",k,"minimal records",sum(freq.values()),"different bad relations",len(freq),
          "distinct planar caps with <=3 interiors",len(caps),"certificate counts",dict(stages),
          "seconds",round(time.monotonic()-start,1),flush=True)
    for typ,obj in special.items():
        print("example (bad/GOOD peel nonempty)",typ,
              "core walk/edges, terminal masks, raw bad, fixed bad, fixed GOOD, disjoint-from-fixed cap faces/mask",
              obj,flush=True)
    peel.cache_clear()
    inner.cache_clear()
```
