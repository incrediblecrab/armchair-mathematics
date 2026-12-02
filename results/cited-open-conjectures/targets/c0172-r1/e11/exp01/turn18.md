```python
import itertools as I
from collections import Counter, defaultdict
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
assert len(cores)==359

@cache(24)
def patches(w):
    out = defaultdict(set)
    n = len(w)
    for i in range(n):
        b = w[i:]+w[:i]+(w[i],)
        s = 1<<b[0]
        out[1].add((s,))
        out[2].add((s,s))
        def grow(x,p):
            if x:
                for pre in ((),(1<<b[0],)):
                    for post in ((),(1<<b[x],)):
                        q = pre+p+post
                        out[len(q)].add(q)
            seen = 1<<b[x]
            for y in range(x+1,n+1):
                bit = 1<<b[y]
                if seen&bit: break
                seen |= bit
                grow(y,p+(seen,))
        grow(0,())
    return {k:np.asarray(list(P),np.uint8) for k,P in out.items()}

pc = np.array([i.bit_count() for i in range(256)],np.uint8)
sh = np.arange(8,dtype=np.uint8)
ids = np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
red = np.bitwise_or.reduce

def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

@cache(None)
def internal(s):
    if not s: return np.zeros(65536,np.uint8)
    b = s&-s
    return internal(s-b)|bits[b.bit_length()-1]

@cache(None)
def tests(s,h):
    v = internal(s)
    B = np.packbits(pc[v[None,:]|np.arange(16,dtype=np.uint8)[:,None]]>=h,
                    axis=1,bitorder="little")
    M = tuple(int.from_bytes(x.tobytes(),"little") for x in B)
    R = tuple(bitset((pc[v]>=3)|((v&m)!=0)) if h==3 else (1<<65536)-1
              for m in (0,4,8,12))
    return M,R,B.view("<u8")[:,:16].copy()

def certifier(a):
    @cache(None)
    def certified(l1,l2,p3,p2,v3,v2,v23):
        S = -1
        anchors = []
        for i,s in enumerate(a):
            b = 1<<i
            h = 1 if l1&b else 2 if l2&b else 3
            M,R,_ = tests(s,h)
            z = 2*bool(p3&b)+bool(p2&b)
            if z: S &= R[z]
            elif v23&b: anchors.append((M[1],M[2]))
            elif v3&b: anchors.append((M[1],M[2],M[4]))
            elif v2&b: anchors.append((M[1],M[2],M[8]))
            else: S &= M[0]
            if not S: return False
        def rec(j,m):
            return bool(m) and (j==len(anchors) or all(rec(j+1,m&b) for b in anchors[j]))
        return rec(0,S)
    return certified

left = defaultdict(Counter)
eligible = Counter()
first = Counter()
for ci,(w,e) in enumerate(cores):
    a = adj(e)
    dg = np.array([s.bit_count() for s in a],np.uint8)
    cert = certifier(a)
    for k,P in patches(w).items():
        d = np.broadcast_to(dg,(len(P),8)).copy()
        for j in range(k):
            d += (P[:,j,None]>>sh)&1
        keep = np.ones(len(P),bool)
        if k>1:
            for j in {0,k-1}:
                keep &= (pc[P[:,j]]!=1) | ((((P[:,j,None]>>sh)&1)!=0)&(d<=3)).any(axis=1)
        Q,d = P[keep],d[keep]
        eligible[k] += len(Q)
        if not len(Q): continue
        l1 = np.packbits(d==1,axis=1,bitorder="little").ravel()
        l2 = np.packbits(d==2,axis=1,bitorder="little").ravel()
        edges = Q&np.roll(Q,-1,axis=1)
        if k==1: edges.fill(0)
        pair,allp = red(edges,axis=1),red(Q,axis=1)
        zero = np.zeros(len(Q),np.uint8)
        def pass_rows(*cols):
            S = np.stack(cols,axis=1)
            u,inv = np.unique(S.view("V7").ravel(),return_inverse=True)
            return np.array([cert(*z.tobytes()) for z in u],bool)[inv]
        keep = ~pass_rows(l1,l2,pair,zero,allp&~pair,zero,zero)
        first["one hub sufficient"] += len(Q)-int(keep.sum())
        Q,l1,l2,edges,allp = (x[keep] for x in (Q,l1,l2,edges,allp))
        for s,t in sorted(I.combinations(range(k),2),key=lambda p:abs(k-2*(p[1]-p[0]))):
            if not len(Q): break
            p3,p2 = red(edges[:,s:t],axis=1),red(edges[:,t:],axis=1)
            if s: p2 |= red(edges[:,:s],axis=1)
            no = ~(p3|p2)
            v23 = no&(Q[:,s]|Q[:,t])
            v3 = (no&~v23)&red(Q[:,s:t+1],axis=1)
            v2 = (no&~(v23|v3))&allp
            keep = ~pass_rows(l1,l2,p3,p2,v3,v2,v23)
            first["two hubs sufficient"] += len(Q)-int(keep.sum())
            Q,l1,l2,edges,allp = (x[keep] for x in (Q,l1,l2,edges,allp))
        for q in Q:
            p = tuple(map(int,q))
            key = min(v[i:]+v[:i] for v in (p,p[::-1]) for i in range(k))
            left[k][ci,key] += 1
    cert.cache_clear()
print("all open contact arcs including repeated complementary walks",sum(eligible.values()),
      "sufficient direct certificates",dict(first),
      "pending by width",[(k,sum(v.values())) for k,v in sorted(left.items())],
      "seconds",round(time.monotonic()-start,1),flush=True)
assert sum(eligible.values())==5003766
patches.cache_clear()

def words(k):
    def rec(w,h):
        if len(w)==k: yield w; return
        for c in range(min(4,h+2)):
            if (w and c==w[-1]) or (k>1 and len(w)==k-1 and c==w[0]): continue
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

totalmiss = 0
for k,L in sorted(left.items()):
    W = tuple(words(k))
    V = np.array(W,np.uint8).T
    full = (1<<len(W))-1
    @cache(None)
    def colors(y):
        if not y: return np.zeros(len(W),np.uint8)
        b = y&-y
        return colors(y-b)|(1<<V[b.bit_length()-1])
    freq,ex = Counter(),{}
    for (ci,p),n in L.items():
        a = adj(cores[ci][1])
        Y = [sum((s>>i&1)<<j for j,s in enumerate(p)) for i in range(8)]
        A = [(s,min(3,s.bit_count()+y.bit_count()),colors(y)) for s,y in zip(a,Y)]
        poss = np.ones(len(W),bool)
        mid = np.full((len(W),16),np.iinfo(np.uint64).max,dtype=np.uint64)
        for s,h,x in A:
            poss &= s.bit_count()+pc[x]>=h
            mid &= tests(s,h)[2][x]
        bad = ~poss
        for j in np.flatnonzero(poss & ~np.any(mid,axis=1)):
            rem = -1
            for s,h,x in A:
                rem &= tests(s,h)[0][x[j]]
                if not rem: bad[j]=True; break
        b = bitset(bad)
        freq[b] += n
        ex.setdefault(b,(ci,p))
    pending = set(freq)
    H = Counter()
    def probe(r,key):
        assert r
        hit = [b for b in pending if not r&b]
        H[key] += sum(freq[b] for b in hit)
        pending.difference_update(hit)
    neq = [[bitset(V[i]!=V[j]) for j in range(k)] for i in range(k)]
    @cache(None)
    def polygons(i,j):
        if j<=i+1: return (full,)
        return tuple({p&q&neq[i][j] for m in range(i+1,j)
                      for p in polygons(i,m) for q in polygons(m,j)})
    for r in polygons(0,k-1):
        probe(r,("polygon",0))
        if not pending: break
    @cache(None)
    def missing(arc):
        y = sum(1<<v for v in arc)
        return tuple(bitset((colors(y)&1<<c)==0) for c in range(4))
    # A triangulated cap obtained by clipping ears and filling the
    # remainder with one hub, a pair, or a triangle of distinct hubs.
    def hubrels(J):
        q = len(J)
        M = missing(J)
        yield 1,M[0]|M[1]|M[2]|M[3]
        for h in range(2,min(q,3)+1):
            for cut in I.combinations(range(q),h):
                perm = I.permutations(range(4),h)
                arcs = [missing(J[s:t+1] if s<t else J[s:]+J[:t+1])
                        for s,t in zip(cut,cut[1:]+cut[:1])]
                r = 0
                for cs in perm:
                    z = full
                    for arc,c in zip(arcs,cs): z &= arc[c]
                    r |= z
                yield h,r
    layer = {(tuple(range(k)),full)}
    depth = 0
    while pending and layer:
        nxt = set()
        for J,extra in sorted(layer):
            for h,r in hubrels(J):
                probe(r&extra,("ears+hub",depth,h))
                if not pending: break
            if not pending: break
            if len(J)>3:
                for i in range(len(J)):
                    x,y = J[i-1],J[(i+1)%len(J)]
                    nxt.add((J[:i]+J[i+1:],extra&neq[x][y]))
        layer = nxt
        depth += 1
    miss = sum(freq[b] for b in pending)
    totalmiss += miss
    print("width",k,"exact ordered records",sum(freq.values()),"distinct raw bad sets",len(freq),
          "direct cap stages",{t:n for t,n in H.items() if n},"no direct cap",miss,
          "seconds",round(time.monotonic()-start,1),flush=True)
    for b in sorted(pending)[:1]:
        ci,p = ex[b]
        print("first direct miss",cores[ci],p,"raw bad orbits",b.bit_count(),flush=True)
    colors.cache_clear()
    missing.cache_clear()
    polygons.cache_clear()

print("direct cap certificates, without peeling any core rows",sum(eligible.values())-totalmiss,
      "of",sum(eligible.values()),"not directly certified",totalmiss,flush=True)
```
