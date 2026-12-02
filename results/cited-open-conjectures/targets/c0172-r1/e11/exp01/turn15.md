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

# Unlike the earlier open strips, allow the uncontacted part of the outer
# facial walk to repeat vertices or edges. It need not bound a simple rim.
# A contact region of zero edge length is handled separately.
@cache(24)
def patches(w):
    L = len(w)
    out = {}
    for i in range(L):
        b = w[i:]+w[:i]+(w[i],)
        old = [len(set(b[m:]))==len(b[m:]) for m in range(L+1)]
        def grow(x,p):
            if x:
                flag = 1 if old[x] else 2
                for pre in ((),(1<<b[0],)):
                    for post in ((),(1<<b[x],)):
                        q = pre+p+post
                        out[q] = out.get(q,0)|flag
            s = 1<<b[x]
            for y in range(x+1,L+1):
                bit = 1<<b[y]
                if s&bit: break
                s |= bit
                grow(y,p+(s,))
        grow(0,())
        for q in ((1<<b[0],),(1<<b[0],)*2):
            out[q] = out.get(q,0)|4
    groups = defaultdict(list)
    for p,f in out.items():
        groups[len(p),bool(f&1),bool(f&4)].append(p)
    return {key:np.asarray(p,np.uint8) for key,p in groups.items()}

pc = np.array([i.bit_count() for i in range(256)],np.uint8)
sh = np.arange(8,dtype=np.uint8)
ids = np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
red = np.bitwise_or.reduce

@cache(None)
def inside(s):
    if not s: return np.zeros(65536,np.uint8)
    bit = s&-s
    return inside(s-bit)|bits[bit.bit_length()-1]

def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

@cache(None)
def tests(s,h):
    v = inside(s)
    B = np.packbits(pc[v[None,:]|np.arange(16,dtype=np.uint8)[:,None]]>=h,
                    axis=1,bitorder="little")
    masks = tuple(int.from_bytes(x.tobytes(),"little") for x in B)
    reliable = tuple(bitset((pc[v]>=h)|((v&m)!=0)) if h==3 else (1<<65536)-1
                     for m in (0,4,8,12))
    return masks,reliable,B.view("<u8")[:,:16].copy()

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

stats = defaultdict(Counter)
left = defaultdict(Counter)
for ci,(w,e) in enumerate(cores):
    a = adj(e)
    dg = np.array([s.bit_count() for s in a],np.uint8)
    cert = certifier(a)
    for (k,old,zero),P in patches(w).items():
        d = np.broadcast_to(dg,(len(P),8)).copy()
        for j in range(k):
            d += (P[:,j,None]>>sh)&1
        keep = np.ones(len(P),bool)
        if not (zero and k==1):
            for j in {0,k-1}:
                keep &= (pc[P[:,j]]!=1) | ((((P[:,j,None]>>sh)&1)!=0)&(d<=3)).any(axis=1)
        H = stats[k]
        if old:
            H["previous"] += int(keep.sum())
            continue
        Q,d = P[keep],d[keep]
        if not len(Q): continue
        H["new"] += len(Q)
        H["zero width contact arc"] += len(Q)*zero
        H["some degree below three"] += int((d<3).any(axis=1).sum())
        l1 = np.packbits(d==1,axis=1,bitorder="little").ravel()
        l2 = np.packbits(d==2,axis=1,bitorder="little").ravel()
        edges = Q&np.roll(Q,-1,axis=1)
        if k==1: edges.fill(0)
        pair,allp = red(edges,axis=1),red(Q,axis=1)
        zeros = np.zeros(len(Q),np.uint8)
        def pass_rows(*cols):
            S = np.stack(cols,axis=1)
            u,inv = np.unique(S.view("V7").ravel(),return_inverse=True)
            return np.array([cert(*z.tobytes()) for z in u],bool)[inv]
        keep = ~pass_rows(l1,l2,pair,zeros,allp&~pair,zeros,zeros)
        H["wheel"] += len(Q)-int(keep.sum())
        Q,l1,l2,edges,allp = (x[keep] for x in (Q,l1,l2,edges,allp))
        for s,t in sorted(I.combinations(range(k),2),key=lambda q:abs(k-2*(q[1]-q[0]))):
            if not len(Q): break
            p3,p2 = red(edges[:,s:t],axis=1),red(edges[:,t:],axis=1)
            if s: p2 |= red(edges[:,:s],axis=1)
            no = ~(p3|p2)
            v23 = no&(Q[:,s]|Q[:,t])
            v3 = (no&~v23)&red(Q[:,s:t+1],axis=1)
            v2 = (no&~(v23|v3))&allp
            keep = ~pass_rows(l1,l2,p3,p2,v3,v2,v23)
            H["two hubs"] += len(Q)-int(keep.sum())
            Q,l1,l2,edges,allp = (x[keep] for x in (Q,l1,l2,edges,allp))
        for q in Q:
            p = tuple(map(int,q))
            key = min(v[i:]+v[:i] for v in (p,p[::-1]) for i in range(k))
            left[k][ci,key] += 1
    cert.cache_clear()

total = sum(stats.values(),Counter())
print("totals",dict(total),"time",round(time.monotonic()-start,1),flush=True)
assert total["previous"]==4126539
print("width, new, first-stage misses, cyclic representatives",
      [(k,H["new"],sum(left[k].values()),len(left[k])) for k,H in sorted(stats.items()) if H["new"]],flush=True)

def words(k):
    def rec(w,h):
        if len(w)==k: yield w; return
        for c in range(min(4,h+2)):
            if (w and c==w[-1]) or (k>1 and len(w)==k-1 and c==w[0]): continue
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

@cache(None)
def partitions(r):
    leaves,seen = set(),set()
    quads = tuple(I.combinations(range(r),4))
    def grow(p):
        if p in seen: return
        seen.add(p)
        changes = False
        for a,b in I.combinations(sorted(set(p)),2):
            if (p.index(a)-p.index(b))%2: continue
            q = canon(tuple(a if c==b else c for c in p))
            if any(q[i]==q[h] and q[j]==q[l] and q[i]!=q[j] for i,j,h,l in quads): continue
            changes = True
            grow(q)
        if not changes: leaves.add(p)
    grow(tuple(range(r)))
    return tuple(leaves)

for k,L in sorted(left.items()):
    if not L: continue
    W = tuple(words(k))
    idx = {w:i for i,w in enumerate(W)}
    V = np.array(W,np.uint8).T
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
    @cache(None)
    def swaps(j,d):
        w = W[j]
        ty = tuple(min(c,c^d) for c in w)
        runs = []
        for i,t in enumerate(ty):
            if not i or ty[i-1]!=t: runs.append([])
            runs[-1].append(i)
        if len(runs)>1 and ty[0]==ty[-1]: runs[0] += runs.pop()
        opts = set()
        for p in partitions(len(runs)):
            B = [tuple(i for h,x in enumerate(p) if x==b for i in runs[h]) for b in sorted(set(p))]
            S = 0
            for z in range(1<<(len(B)-1)):
                v = list(w)
                for h,block in enumerate(B[:-1]):
                    if z>>h&1:
                        for i in block: v[i] ^= d
                S |= 1<<idx[canon(v)]
            opts.add(S)
        return opts
    def peel(S):
        while True:
            t,remain = S,S
            while remain:
                bit = remain&-remain
                remain -= bit
                j = bit.bit_length()-1
                if any(not any(o&S==o for o in swaps(j,d)) for d in (1,2,3)): t ^= bit
            if t==S: return S
            S=t
    def arc(s,t):
        return sum(1<<((s+i)%k) for i in range((t-s)%k+1))
    caps = []
    for h in range(1,min(3,k)+1):
        D = {}
        for cuts in ([(0,)] if h==1 else I.combinations(range(k),h)):
            av = ([15^colors((1<<k)-1)] if h==1 else
                  [15^colors(arc(s,t)) for s,t in zip(cuts,cuts[1:]+cuts[:1])])
            ok = np.ones(len(W),bool)
            for l in range(1,h+1):
                for sub in I.combinations(av,l): ok &= pc[red(sub)]>=l
            R = bitset(ok)
            assert R
            D.setdefault(R,cuts)
        caps.append(D)
    stages = Counter()
    misses,hits = [],[]
    for b,n in freq.items():
        direct = next((h for h,D in enumerate(caps,1) if any(not R&b for R in D)),0)
        if direct:
            stages["raw disjoint",direct] += n
            continue
        g = peel(b)
        if not g:
            stages["peeled empty",0] += n
            continue
        sep = next((h for h,D in enumerate(caps,1) if any(not R&g for R in D)),0)
        stages["fixed",sep] += n
        if not sep:
            misses.append((ex[b],g.bit_count(),n))
            for h,D in enumerate(caps,1):
                for R,cuts in D.items():
                    if R&g==R: hits.append((ex[b],h,cuts,R.bit_count()))
    print("width",k,"distinct bad sets",len(freq),"certificates",sorted(stages.items()),
          "unseparated weight",sum(x[-1] for x in misses),"first miss",misses[:1],
          "first contained relation",hits[:1],"seconds",round(time.monotonic()-start,1),flush=True)
    colors.cache_clear()
    swaps.cache_clear()
```
