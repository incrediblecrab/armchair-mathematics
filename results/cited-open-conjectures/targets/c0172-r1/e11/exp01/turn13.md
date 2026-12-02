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
                x,_,z = v[:3]
                if x!=z and not (a[x]>>z&1) and D-(a[x].bit_count()<3)-(a[z].bit_count()<3)>=6:
                    N.add(norm((x,)+v[2:],e+((x,z),),8))
        L = N-C
        C.update(L)
    return sorted(C)

@cache(20)
def patches(w):
    out = defaultdict(set)
    L = len(w)
    for i in range(L):
        b = w[i:]+w[:i]+(w[i],)
        masks = {}
        for x in range(L+1):
            s = 0
            for y in range(x,L+1):
                if s>>b[y]&1: break
                s |= 1<<b[y]
                masks[x,y] = s
        for m in range(1,L+1):
            if (m,L) not in masks: continue
            def walk(x,p):
                if x==m:
                    for pre in ((),(1<<b[0],)):
                        for post in ((),(1<<b[m],)):
                            Q = pre+p+post
                            out[len(Q)].add(Q)
                    return
                for y in range(x+1,m+1):
                    if (x,y) not in masks: break
                    walk(y,p+(masks[x,y],))
            walk(0,())
    return {k:np.asarray(sorted(v),dtype=np.uint8) for k,v in out.items()}

pc = np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
sh = np.arange(8,dtype=np.uint8)
ids = np.arange(65536,dtype=np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
red = np.bitwise_or.reduce

@cache(None)
def internal(s):
    if not s: return np.zeros(65536,np.uint8)
    bit = s&-s
    return internal(s-bit)|bits[bit.bit_length()-1]

def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

@cache(None)
def tests(s,h):
    v = internal(s)
    good = pc[v]>=h
    guarantee = tuple(bitset(np.ones(len(v),bool) if h<=2 else good|((v&c)!=0))
                      for c in (0,4,8,12))
    return (bitset(good),tuple(bitset(pc[v|(1<<c)]>=h) for c in range(4)),guarantee)

def certifier(a):
    @cache(None)
    def certified(low1,low2,pair3,pair2,single3,single2,single23):
        S = -1
        anchors = []
        for i,s in enumerate(a):
            b = 1<<i
            h = 1 if low1&b else 2 if low2&b else 3
            plain,pts,reliable = tests(s,h)
            z = 2*bool(pair3&b)+bool(pair2&b)
            if z: S &= reliable[z]
            elif single23&b: anchors.append((len((0,1)),(0,1),pts))
            elif single3&b: anchors.append((3,(0,1,2),pts))
            elif single2&b: anchors.append((3,(0,1,3),pts))
            else: S &= plain
            if not S: return False
        anchors.sort(key=lambda t:t[0])
        def allrows(i,S):
            if not S: return False
            if i==len(anchors): return True
            _,allowed,pts = anchors[i]
            return all(allrows(i+1,S&pts[c]) for c in allowed)
        return allrows(0,S)
    return certified

cores = coregen()
assert len(cores)==359
counts = defaultdict(Counter)
left = defaultdict(Counter)
degdist = Counter()
for ci,(w,e) in enumerate(cores):
    a = adj(e)
    dg = np.array([s.bit_count() for s in a],dtype=np.uint8)
    cert = certifier(a)
    for k,P in patches(w).items():
        d = np.broadcast_to(dg,(len(P),8)).copy()
        for j in range(k):
            d += (P[:,j,None]>>sh)&1
        minimal = np.ones(len(P),bool)
        for j in {0,k-1}:
            minimal &= (pc[P[:,j]]!=1) | ((((P[:,j,None]>>sh)&1)!=0)&(d<=3)).any(axis=1)
        H = counts[k]
        H["old"] += int((minimal & (d>=3).all(axis=1)).sum())
        take = minimal & (d<3).any(axis=1)
        Q = P[take]
        if not len(Q): continue
        d = d[take]
        H["low"] += len(Q)
        u,nn = np.unique((d==2).sum(axis=1),return_counts=True)
        for z,n in zip(u,nn): degdist[int(z)] += int(n)
        L1 = np.packbits(d==1,axis=1,bitorder="little").ravel()
        L2 = np.packbits(d==2,axis=1,bitorder="little").ravel()
        edges = Q&np.roll(Q,-1,axis=1)
        if k==1: edges.fill(0)
        pair = red(edges,axis=1)
        allp = red(Q,axis=1)
        single = allp&~pair
        zero = np.zeros(len(Q),np.uint8)
        def pass_rows(*cols):
            S = np.stack(cols,axis=1)
            u,inv = np.unique(S.view("V7").ravel(),return_inverse=True)
            return np.array([cert(*z.tobytes()) for z in u],bool)[inv]
        keep = ~pass_rows(L1,L2,pair,zero,single,zero,zero)
        H["wheel"] += len(keep)-int(keep.sum())
        Q,L1,L2,edges,allp = (x[keep] for x in (Q,L1,L2,edges,allp))
        for s,t in sorted(I.combinations(range(k),2),key=lambda p:abs(k-2*(p[1]-p[0]))):
            if not len(Q): break
            p3,p2 = red(edges[:,s:t],axis=1),red(edges[:,t:],axis=1)
            if s: p2 |= red(edges[:,:s],axis=1)
            no = ~(p3|p2)
            v23 = no&(Q[:,s]|Q[:,t])
            v3 = (no&~v23)&red(Q[:,s:t+1],axis=1)
            v2 = (no&~(v23|v3))&allp
            keep = ~pass_rows(L1,L2,p3,p2,v3,v2,v23)
            H["split"] += len(keep)-int(keep.sum())
            Q,L1,L2,edges,allp = (x[keep] for x in (Q,L1,L2,edges,allp))
        for q in Q:
            p = tuple(map(int,q))
            key = min(v[i:]+v[:i] for v in (p,p[::-1]) for i in range(k))
            left[k][ci,key] += 1
    cert.cache_clear()
print("width, old, newly included with degree below three, wheel, split, remaining, representatives")
for k,H in sorted(counts.items()):
    print(k,H["old"],H["low"],H["wheel"],H["split"],sum(left[k].values()),len(left[k]))
assert sum(H["old"] for H in counts.values())==2917666
print("low records by number of actual degree-two vertices",sorted(degdist.items()),
      "seconds",round(time.monotonic()-start,1),flush=True)

def words(k):
    def rec(w,h):
        if len(w)==k: yield w; return
        for c in range(min(4,h+2)):
            if (w and c==w[-1]) or (k>1 and len(w)==k-1 and c==w[0]): continue
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

@cache(None)
def everytest(s,h):
    M = pc[internal(s)[None,:]|np.arange(16,dtype=np.uint8)[:,None]]>=h
    B = np.packbits(M,axis=1,bitorder="little")
    return tuple(int.from_bytes(x.tobytes(),"little") for x in B)

def union(xs):
    a = 0
    for x in xs: a |= x
    return a

@cache(None)
def maxparts(r):
    quads = tuple(I.combinations(range(r),4))
    leaves,seen = set(),set()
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

for k,C in sorted(left.items()):
    if not C: continue
    W = tuple(words(k))
    idx = {w:i for i,w in enumerate(W)}
    V = np.array(W,np.uint8).T
    @cache(None)
    def colors(y):
        if not y: return np.zeros(len(W),np.uint8)
        v = y&-y
        return colors(y-v) | (1<<V[v.bit_length()-1])
    freq,ex = Counter(),{}
    @cache(None)
    def rowtest(sig):
        S = -1
        for s,h,x in sig:
            S &= everytest(s,h)[x]
            if not S: return False
        return True
    for (ci,p),n in C.items():
        a = adj(cores[ci][1])
        ys = [sum((s>>i&1)<<j for j,s in enumerate(p)) for i in range(8)]
        order = sorted(range(8),key=lambda i:(a[i].bit_count()+ys[i].bit_count(),a[i].bit_count()))
        A = [(a[i],min(3,a[i].bit_count()+ys[i].bit_count()),colors(ys[i])) for i in order]
        possible = np.ones(len(W),bool)
        quick = np.full(len(W),np.iinfo(np.uint64).max,dtype=np.uint64)
        for s,h,x in A:
            possible &= s.bit_count()+pc[x]>=h
            m = np.array([v&((1<<64)-1) for v in everytest(s,h)],np.uint64)
            quick &= m[x]
        bad = ~possible
        for j in np.flatnonzero(possible & (quick==0)):
            bad[j] = not rowtest(tuple((s,h,int(x[j])) for s,h,x in A))
        b = bitset(bad)
        freq[b] += n
        ex.setdefault(b,(ci,p))
        if rowtest.cache_info().currsize>150000: rowtest.cache_clear()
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
            misses.append((ex[b],g,n))
            for h,D in enumerate(caps,1):
                for R,cuts in D.items():
                    if R&g==R: hits.append((ex[b],h,cuts,R.bit_count()))
    print("width",k,"distinct bad sets",len(freq),"certificates",sorted(stages.items()),
          "unseparated sets/weight",len(misses),sum(x[-1] for x in misses),
          "contained actual cap hits",hits[:1],"seconds",round(time.monotonic()-start,1),flush=True)
    for (ci,p),g,n in misses[:2]:
        print("not separated",ci,cores[ci],p,"fixed size",g.bit_count(),"weight",n,flush=True)
    swaps.cache_clear()
    rowtest.cache_clear()
    colors.cache_clear()
    if time.monotonic()-start>235: break
```
