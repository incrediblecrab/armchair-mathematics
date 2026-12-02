```python
import itertools as I
from functools import lru_cache as cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
k = 8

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

@cache(48)
def patches(w,k):
    out = set()
    for i in range(len(w)):
        b = w[i:]+w[:i]+(w[i],)
        masks = {}
        for x in range(len(b)):
            s = 0
            for y in range(x,len(b)):
                if s>>b[y]&1: break
                s |= 1<<b[y]; masks[x,y] = s
        for m in range(max(1,k-2),len(b)):
            if (m,len(b)-1) not in masks: continue
            def walk(x,prev):
                j = len(prev)
                if j==k-1:
                    if (x,m) in masks: out.add(prev+(masks[x,m],))
                    return
                for y in range(x+int(j!=0),m-(k-j-2)+1):
                    if (x,y) not in masks: break
                    walk(y,prev+(masks[x,y],))
            walk(0,())
    return np.array(sorted(out),dtype=np.uint8).reshape(-1,k)

def words(n):
    def rec(w,h):
        if len(w)==n: yield w; return
        for c in range(min(4,h+2)):
            if w and c==w[-1] or len(w)==n-1 and c==w[0]: continue
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

def mask(xs):
    a = 0
    for x in xs: a |= 1<<x
    return a

W = tuple(words(k))
idx = {w:i for i,w in enumerate(W)}
full = (1<<len(W))-1
E = np.array([[mask(c for j,c in enumerate(w) if y>>j&1) for w in W]
              for y in range(1<<k)],dtype=np.uint8)

# It suffices to test maximal noncrossing partitions compatible with the
# pairs: merging blocks can only shrink the independent-swap orbit.
@cache(None)
def options(typ):
    # First contract adjacent terminals of the same pair on the proper rim.
    runs = []
    for i,t in enumerate(typ):
        if not i or typ[i-1]!=t: runs.append([])
        runs[-1].append(i)
    if len(runs)>1 and typ[0]==typ[-1]:
        runs[0] += runs.pop()
    r = len(runs)
    if r==1: return ((tuple(range(k)),),)
    quads = tuple(I.combinations(range(r),4))
    leaves = set()
    visited = set()
    def grow(p):
        if p in visited: return
        visited.add(p)
        changes = False
        for a,b in I.combinations(sorted(set(p)),2):
            if (p.index(a)-p.index(b))%2: continue
            q = canon(tuple(a if c==b else c for c in p))
            if any(q[i]==q[h] and q[j]==q[l] and q[i]!=q[j] for i,j,h,l in quads): continue
            changes = True
            grow(q)
        if not changes: leaves.add(p)
    grow(tuple(range(r)))
    return tuple(tuple(tuple(i for j,b in enumerate(p) if b==v for i in runs[j])
                       for v in sorted(set(p))) for p in leaves)

@cache(None)
def swaps(j,delta):
    w = W[j]
    typ = tuple(min(c,c^delta) for c in w)
    out = set()
    for P in options(typ):
        # Complementary choices differ only by a global color permutation.
        orb = 0
        for z in range(1<<(len(P)-1)):
            v = list(w)
            for t,block in enumerate(P[:-1]):
                if z>>t&1:
                    for i in block: v[i] ^= delta
            orb |= 1<<idx[canon(v)]
        out.add(orb)
    return out

@cache(None)
def peel(S):
    r = 0
    while True:
        t = S
        left = S
        while left:
            bit = left&-left
            left -= bit
            j = bit.bit_length()-1
            if any(not any(o&S==o for o in swaps(j,d)) for d in (1,2,3)): t ^= bit
        if t==S: return S,r
        S = t
        r += 1

pc = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
ids = np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
@cache(None)
def inside(s):
    if not s: return np.zeros(65536,np.uint8)
    bit = s&-s
    return inside(s-bit)|bits[bit.bit_length()-1]

@cache(None)
def tests(s):
    M = pc[inside(s)[None,:]|np.arange(16,dtype=np.uint8)[:,None]]>=3
    pack = np.packbits(M,axis=1,bitorder="little")
    tab = pack.view("<u8")
    return (s.bit_count()+pc[:16]>=3,tab[:,0].copy(),tab[:,1:16].copy(),
            tuple(int.from_bytes(x.tobytes(),"little") for x in pack))

def badbatch(A,T):
    shape = (len(T),len(W))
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

def incidence(P):
    T = np.zeros((len(P),8),dtype=np.uint8)
    for j in range(k):
        T |= (((P[:,j,None]>>np.arange(8,dtype=np.uint8))&1)<<j)
    return T

cores = coregen()
assert len(cores)==359
freq = Counter()
ex = {}
counts = Counter()
for ci,(w,e) in enumerate(cores):
    a = adj(e)
    P = patches(w,k)
    T = incidence(P)
    d = pc[T]+np.array([s.bit_count() for s in a],dtype=np.uint8)
    keep = (d>=3).all(axis=1)
    for j in (0,k-1):
        keep &= (pc[P[:,j]]!=1) | ((((T>>j)&1)!=0)&(d==3)).any(axis=1)
    Q = P[keep]
    counts["patch records"] += len(Q)
    counts["represented cores"] += bool(len(Q))
    if not len(Q): continue
    # The open rim is retained in Q for reconstruction, but its position
    # is immaterial for tests depending only on cyclically ordered ports.
    def packed(M):
        return np.ascontiguousarray(M).view("<u8").ravel()
    key = packed(Q).copy()
    for V in (Q,Q[:,::-1]):
        cur = packed(V)
        for _ in range(k):
            key = np.minimum(key,cur)
            cur = (cur>>8)|(cur<<56)
    unique,where,weights = np.unique(key,return_index=True,return_counts=True)
    rep = unique.view(np.uint8).reshape(-1,k)
    counts["row tables computed"] += len(rep)
    A = [tests(s) for s in a]
    T = incidence(rep)
    for lo in range(0,len(T),192):
        B = badbatch(A,T[lo:lo+192])
        u,ii,inv = np.unique(B.view(np.dtype((np.void,B.shape[1]))).ravel(),
                              return_index=True,return_inverse=True)
        ns = np.bincount(inv,weights=weights[lo:lo+len(B)])
        for z,i,n in zip(u,ii,ns):
            b = int.from_bytes(z.tobytes(),"little")
            freq[b] += int(n)
            if b and b not in ex:
                ex[b] = (ci,tuple(map(int,Q[where[lo+i]])),tuple(map(int,rep[lo+i])))
    if ci%80==0: print("core",ci,"records",counts["patch records"],"time",round(time.monotonic()-start,1),flush=True)

surv = Counter()
example = {}
steps = Counter()
for b,n in freq.items():
    g,r = peel(b)
    counts["some bad"] += bool(b)*n
    counts["surviving"] += bool(g)*n
    steps[r,bool(g)] += n
    if g:
        surv[g] += n
        example.setdefault(g,ex[b])
print("k",k,"cycle orbits",len(W),"counts",dict(counts),"bad sets",len(freq),
      "fixed sets",len(surv),"rounds",sorted(steps.items()),"seconds",round(time.monotonic()-start,1),flush=True)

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

neq = {(a,b):mask(j for j,w in enumerate(W) if w[a]!=w[b]) for a,b in I.combinations(range(k),2)}
allow = [[mask(j for j,w in enumerate(W) if all(w[i]!=c for i in range(k) if s>>i&1))
          for c in range(4)] for s in range(1<<k)]
@cache(None)
def extrel(U,H):
    S = 0
    for cs in I.product(range(4),repeat=len(U)):
        if any(cs[a]==cs[b] for a,b in H): continue
        m = full
        for u,c in zip(U,cs): m &= allow[u][c]
        S |= m
    return S
def relation(F,n):
    U,H,r = [0]*n,set(),full
    for f in F:
        for x,y in I.combinations(sorted(f),2):
            if y<k: r &= neq[x,y]
            elif x<k: U[y-k] |= 1<<x
            else: H.add((x-k,y-k))
    return r&extrel(tuple(U),tuple(sorted(H)))

pending = dict(surv)
for n in range(4):
    R = {}
    for F in disks(k,n):
        rel = relation(F,n)
        assert rel
        R.setdefault(rel,F)
    if n<=1:
        assert all(peel(rel)[0]==rel for rel in R)
    hits = [(g,rel) for g in pending for rel in R if rel&g==rel]
    after = {g:c for g,c in pending.items() if all(g&rel for rel in R)}
    print("interior",n,"disks",len(disks(k,n)),"relations",len(R),"contained hits",len(hits),
          "still not disjoint-cap certified: records/sets",sum(after.values()),len(after),
          "seconds",round(time.monotonic()-start,1),flush=True)
    if hits:
        g,rel = hits[0]
        ci,Q,p = example[g]
        print("CONTAINED",hex(g),"actual walk and edges",cores[ci],"actual masks",Q,
              "cyclic masks for cap",p,"cap faces",R[rel],"relation",hex(rel),flush=True)
        break
    if not after: break
    pending = after
else:
    for g,c in list(pending.items())[:5]:
        ci,Q,p = example[g]
        print("NOT SEPARATED",c,hex(g),cores[ci],Q,p,flush=True)
```
