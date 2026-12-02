```python
import itertools as I
from collections import Counter, defaultdict
from functools import lru_cache as cache
import time
import numpy as np

start = time.monotonic()

# A second single-interface geometry: the whole outer rim is in U and
# the touched disk is inside a different face of G[U]. Inverting that
# face gives an active outer walk and one reserved (possibly nontriangular)
# rim face. Never add an edge inside the reserved face.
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

def cores(r):
    w = tuple(range(r))
    L = {norm(w,tuple(zip(w,w[1:]+w[:1])),r)}
    for n in range(r,8):
        L = {norm(w[:i]+(x,n)+w[i:],e+((x,n),),n+1)
             for w,e in L for i,x in enumerate(w)}
    L = {(w,e) for w,e in L if sum(max(0,3-s.bit_count()) for s in adj(e))>=6}
    C = set(L)
    while L:
        N = set()
        for w,e in L:
            a = adj(e)
            D = sum(max(0,3-s.bit_count()) for s in a)
            for i in range(len(w)):
                v = w[i:]+w[:i]
                x,_,z = v[:3]
                if x!=z and not (a[x]>>z&1) and D-(a[x].bit_count()<3)-(a[z].bit_count()<3)>=6:
                    N.add(norm((x,)+v[2:],e+((x,z),),8))
        L = N-C
        C.update(L)
    return C

def abstract(e):
    a = adj(e)
    groups = defaultdict(list)
    for i,x in enumerate(a): groups[x.bit_count()].append(i)
    return min(tuple(sum(1<<j for j in range(i) if a[x]>>v[j]&1)
                     for i,x in enumerate(v))
               for prod in I.product(*(I.permutations(groups[d]) for d in sorted(groups)))
               for v in [sum(prod,())])

def cycle(p):
    return min(v[i:]+v[:i] for v in (p,p[::-1]) for i in range(len(p)))

@cache(None)
def patches(w):
    L = len(w)
    doubled = w+w
    M = {}
    for x in range(L):
        s = 0
        for y in range(x,x+L):
            b = 1<<doubled[y]
            if s&b: break
            s |= b
            M[x,y-x] = s
    ans = set()
    for k in range(2,L+1):
        for cuts in I.combinations(range(L),k):
            p = tuple(M.get((s,(t-s)%L),0) for s,t in zip(cuts,cuts[1:]+cuts[:1]))
            if all(p): ans.add(cycle(p))
    return sorted(ans)

pc = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
ids = np.arange(65536,dtype=np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
@cache(None)
def inside(s):
    if not s: return np.zeros(65536,np.uint8)
    bit = s&-s
    return inside(s-bit)|bits[bit.bit_length()-1]

def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

@cache(None)
def test(s):
    v = inside(s)
    good = pc[v]>=3
    return (bitset(good),tuple(bitset(pc[v|(1<<c)]>=3) for c in range(4)),
            tuple(bitset(good|((v&h)!=0)) for h in (0,4,8,12)))

def certifier(a):
    A = [test(s) for s in a]
    @cache(None)
    def certified(pair3,pair2,single3,single2,single23):
        S = -1
        anchors = []
        for i,(plain,pts,reliable) in enumerate(A):
            b = 1<<i
            h = 2*bool(pair3&b)+bool(pair2&b)
            if h: S &= reliable[h]
            elif single23&b: anchors.append((a[i].bit_count(),(0,1),pts))
            elif single3&b: anchors.append((a[i].bit_count(),(0,1,2),pts))
            elif single2&b: anchors.append((a[i].bit_count(),(0,1,3),pts))
            else: S &= plain
            if not S: return False
        anchors.sort(key=lambda t:(t[0],len(t[1])))
        def allrows(i,S):
            if not S: return False
            if i==len(anchors): return True
            _,allowed,pts = anchors[i]
            return all(allrows(i+1,S&pts[c]) for c in allowed)
        return allrows(0,S)
    return certified

def union(xs):
    s = 0
    for x in xs: s |= x
    return s

allcores = defaultdict(set)
for r in range(3,9):
    C = cores(r)
    for rec in C: allcores[rec].add(r)
    print("reserved simple rim length",r,"plane records",len(C),flush=True)
print("union plane records",len(allcores),"abstract cores",len({abstract(e) for w,e in allcores}),
      "seconds",round(time.monotonic()-start,1),flush=True)

counts = defaultdict(Counter)
left = defaultdict(list)
for (w,e),rims in sorted(allcores.items()):
    a = adj(e)
    cert = certifier(a)
    for p in patches(w):
        k = len(p)
        if any(s.bit_count()+sum(q>>i&1 for q in p)<3 for i,s in enumerate(a)): continue
        H = counts[k]
        H["eligible"] += 1
        es = tuple(x&y for x,y in zip(p,p[1:]+p[:1]))
        allp = union(p)
        pair = union(es)
        if cert(pair,0,allp&~pair,0,0):
            H["wheel"] += 1
            continue
        for s,t in sorted(I.combinations(range(k),2),key=lambda q:abs(k-2*(q[1]-q[0]))):
            p3,p2 = union(es[s:t]),union(es[:s]+es[t:])
            no = ~(p3|p2)
            v23 = no&(p[s]|p[t])
            v3 = (no&~v23)&union(p[s:t+1])
            v2 = (no&~(v23|v3))&allp
            if cert(p3,p2,v3,v2,v23):
                H["two_hubs"] += 1
                break
        else:
            left[k].append((w,e,p))
    cert.cache_clear()
print("by width: eligible, wheel, two adjacent hubs, require exact follow-up",
      [(k,h["eligible"],h["wheel"],h["two_hubs"],len(left[k])) for k,h in sorted(counts.items())],
      "seconds",round(time.monotonic()-start,1),flush=True)

def words(k):
    def rec(w,h):
        if len(w)==k: yield w; return
        for c in range(min(4,h+2)):
            if (w and c==w[-1]) or (len(w)==k-1 and c==w[0]): continue
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

@cache(None)
def alltest(s):
    M = pc[inside(s)[None,:]|np.arange(16,dtype=np.uint8)[:,None]]>=3
    B = np.packbits(M,axis=1,bitorder="little")
    return B.view("<u8")[:,:16].copy(), tuple(int.from_bytes(x.tobytes(),"little") for x in B)

def exactbad(a,p,E):
    T = [sum((s>>i&1)<<j for j,s in enumerate(p)) for i in range(8)]
    A = [(alltest(s),E[y]) for s,y in zip(a,T)]
    mid = np.full((E.shape[1],16),np.iinfo(np.uint64).max,dtype=np.uint64)
    poss = np.ones(E.shape[1],bool)
    for s,((v,_),x) in zip(a,A):
        mid &= v[x]
        poss &= s.bit_count()+pc[x]>=3
    bad = ~poss
    for j in np.flatnonzero(poss & ~np.any(mid,axis=1)):
        S = -1
        for (_,v),x in A:
            S &= v[x[j]]
            if not S: bad[j]=True; break
    return bitset(bad)

@cache(None)
def maxparts(r):
    quads = tuple(I.combinations(range(r),4))
    leaves,visited = set(),set()
    def grow(p):
        if p in visited: return
        visited.add(p)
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
    if not L: continue
    W = tuple(words(k))
    idx = {w:i for i,w in enumerate(W)}
    V = np.array(W,np.uint8).T
    E = np.zeros((1<<k,len(W)),np.uint8)
    for j in range(k):
        E[1<<j:2<<j] = E[:1<<j] | (1<<V[j])
    freq,ex = Counter(),{}
    for w,e,p in L:
        b = exactbad(adj(e),p,E)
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
            blocks = [tuple(i for h,x in enumerate(p) if x==b for i in runs[h]) for b in sorted(set(p))]
            S = 0
            for z in range(1<<(len(blocks)-1)):
                v = list(w)
                for h,block in enumerate(blocks[:-1]):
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
            av = ([15^E[-1]] if h==1 else
                  [15^E[arc(s,t)] for s,t in zip(cuts,cuts[1:]+cuts[:1])])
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
            misses.append((ex[b],g,n))
            for h,D in enumerate(caps,1):
                for R,cuts in D.items():
                    if R&g==R: hits.append((ex[b],h,cuts,R.bit_count()))
    print("width",k,"distinct bad sets",len(freq),"certificates",sorted(stages.items()),
          "unseparated sets/weight",len(misses),sum(x[-1] for x in misses),
          "contained hits",hits[:1],"seconds",round(time.monotonic()-start,1),flush=True)
    for obj,g,n in misses[:2]:
        print("not separated",obj,"fixed size",g.bit_count(),"weight",n,flush=True)
    swaps.cache_clear()
```
