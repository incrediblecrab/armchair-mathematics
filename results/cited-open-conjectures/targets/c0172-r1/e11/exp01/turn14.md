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

# Invert the sphere so the single contact face is active. All other faces
# are triangles except possibly the original unbounded face. Its boundary
# walk need not be simple. Expose bounded faces by deleting nonbridge outer
# edges; in reverse this needs at most one clip longer than a triangle.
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
        excess = 21-len(e)-len(w)
        assert excess>=0
        for i in range(len(w)):
            v = w[i:]+w[:i]
            x = v[0]
            for h in range(2,len(v)-1 if not excess else 3):
                z = v[h]
                if x==z or (a[x]>>z&1) or D-(a[x].bit_count()<3)-(a[z].bit_count()<3)<6:
                    continue
                N.add(norm((x,)+v[h:],e+((x,z),),8))
    L = N-C
    C.update(L)
print("active face records by exceptional facial excess",
      sorted(Counter(21-len(w)-len(e) for w,e in C).items()),flush=True)
assert sum(len(w)+len(e)==21 for w,e in C)==359

def cycle(p):
    return min(v[i:]+v[:i] for v in (p,p[::-1]) for i in range(len(p)))

@cache(None)
def patches(w):
    n = len(w)
    out = set()
    if len(set(w))==n:
        out.add((sum(1<<x for x in w),))
    M = {}
    for i in range(n):
        bits = 1<<w[i]
        for j in range(1,n):
            v = 1<<w[(i+j)%n]
            if bits&v: break
            bits |= v
            M[i,j] = bits
    for k in range(2,n+1):
        for cuts in I.combinations(range(n),k):
            p = tuple(M.get((s,(t-s)%n),0) for s,t in zip(cuts,cuts[1:]+cuts[:1]))
            if all(p): out.add(cycle(p))
    return sorted(out)

pc = np.array([i.bit_count() for i in range(256)],np.uint8)
ids = np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def union(xs):
    a = 0
    for x in xs: a |= x
    return a

@cache(None)
def inside(s):
    if not s: return np.zeros(65536,np.uint8)
    b = s&-s
    return inside(s-b)|bits[b.bit_length()-1]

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
    def certified(hs,p3,p2,v3,v2,v23):
        S = -1
        anchors = []
        for i,(s,h) in enumerate(zip(a,hs)):
            m = 1<<i
            M,R,_ = tests(s,h)
            z = 2*bool(p3&m)+bool(p2&m)
            if z: S &= R[z]
            elif v23&m: anchors.append((M[1],M[2]))
            elif v3&m: anchors.append((M[1],M[2],M[4]))
            elif v2&m: anchors.append((M[1],M[2],M[8]))
            else: S &= M[0]
            if not S: return False
        def rec(j,m):
            return bool(m) and (j==len(anchors) or all(rec(j+1,m&b) for b in anchors[j]))
        return rec(0,S)
    return certified

left = defaultdict(list)
stats = defaultdict(Counter)
for w,e in sorted(C):
    a = adj(e)
    cert = certifier(a)
    for p in patches(w):
        k = len(p)
        d = tuple(min(3,s.bit_count()+sum(q>>i&1 for q in p)) for i,s in enumerate(a))
        key = (k,min(d)<3)
        H = stats[key]
        H["records"] += 1
        es = tuple(x&y for x,y in zip(p,p[1:]+p[:1])) if k>1 else (0,)
        allp,pair = union(p),union(es)
        if cert(d,pair,0,allp&~pair,0,0):
            H["wheel"] += 1
            continue
        for s,t in sorted(I.combinations(range(k),2),key=lambda q:abs(k-2*(q[1]-q[0]))):
            p3,p2 = union(es[s:t]),union(es[:s]+es[t:])
            no = ~(p3|p2)
            v23 = no&(p[s]|p[t])
            v3 = (no&~v23)&union(p[s:t+1])
            v2 = (no&~(v23|v3))&allp
            if cert(d,p3,p2,v3,v2,v23):
                H["split"] += 1
                break
        else:
            left[k].append((w,e,p,d))
    cert.cache_clear()
print("actual-degree class (some degree below three), total, wheel, split, left",
      [(flag,*(sum(v[z] for (k,f),v in stats.items() if f==flag)
                 for z in ("records","wheel","split")),
        sum(min(d)<3 if flag else min(d)>=3 for L in left.values() for _,_,_,d in L))
       for flag in (False,True)],"seconds",round(time.monotonic()-start,1),flush=True)

def words(k):
    def rec(w,h):
        if len(w)==k: yield w; return
        for c in range(min(4,h+2)):
            if (w and c==w[-1]) or (k>1 and len(w)==k-1 and c==w[0]): continue
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

@cache(None)
def maxparts(r):
    quads = tuple(I.combinations(range(r),4))
    leaves,seen = set(),set()
    def grow(p):
        if p in seen: return
        seen.add(p)
        changed = False
        for a,b in I.combinations(sorted(set(p)),2):
            if (p.index(a)-p.index(b))%2: continue
            q = canon(tuple(a if c==b else c for c in p))
            if any(q[i]==q[h] and q[j]==q[l] and q[i]!=q[j] for i,j,h,l in quads): continue
            changed = True
            grow(q)
        if not changed: leaves.add(p)
    grow(tuple(range(r)))
    return tuple(leaves)

for k,L in sorted(left.items()):
    W = tuple(words(k))
    idx = {w:i for i,w in enumerate(W)}
    V = np.array(W,np.uint8).T
    @cache(None)
    def colors(y):
        if not y: return np.zeros(len(W),np.uint8)
        bit = y&-y
        return colors(y-bit)|(1<<V[bit.bit_length()-1])
    freq,ex = Counter(),{}
    for w,e,p,d in L:
        a = adj(e)
        Y = [sum((s>>i&1)<<j for j,s in enumerate(p)) for i in range(8)]
        A = [(s,h,colors(y),tests(s,h)) for s,h,y in zip(a,d,Y)]
        poss = np.ones(len(W),bool)
        mid = np.full((len(W),16),np.iinfo(np.uint64).max,dtype=np.uint64)
        for s,h,x,(_,_,v) in A:
            poss &= s.bit_count()+pc[x]>=h
            mid &= v[x]
        bad = ~poss
        for j in np.flatnonzero(poss & ~np.any(mid,axis=1)):
            bits_left = -1
            for _,_,x,(v,_,_) in A:
                bits_left &= v[x[j]]
                if not bits_left: bad[j]=True; break
        b = bitset(bad)
        freq[b] += 1
        ex.setdefault(b,(w,e,p))
    @cache(None)
    def swaps(j,d):
        w = W[j]
        typ = tuple(min(c,c^d) for c in w)
        runs = []
        for i,t in enumerate(typ):
            if not i or typ[i-1]!=t: runs.append([])
            runs[-1].append(i)
        if len(runs)>1 and typ[0]==typ[-1]: runs[0] += runs.pop()
        opts = set()
        for p in maxparts(len(runs)):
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
                for sub in I.combinations(av,l): ok &= pc[np.bitwise_or.reduce(sub)]>=l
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
    print("width",k,"exact follow-ups",len(L),"distinct bad sets",len(freq),
          "certificates",sorted(stages.items()),"unseparated weight",sum(x[-1] for x in misses),
          "first miss",misses[:1],"first contained relation",hits[:1],
          "seconds",round(time.monotonic()-start,1),flush=True)
    colors.cache_clear()
    swaps.cache_clear()
```
