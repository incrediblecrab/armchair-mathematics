```python
import itertools as I
from collections import Counter, defaultdict
from functools import lru_cache as cache
import time
import numpy as np

start = time.monotonic()

def canon(w):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in w)

def norm(w, e, n):
    walks = [v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w))]
    b = min(map(canon, walks))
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
    return b, best

def adj(e):
    a = [0]*8
    for x,y in e:
        a[x] |= 1<<y
        a[y] |= 1<<x
    return tuple(a)

def coregen():
    L = {((0,1), ((0,1),))}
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
                if s>>b[y]&1:
                    break
                s |= 1<<b[y]
                masks[x,y] = s
        for m in range(7,L+1):
            if (m,L) not in masks:
                continue
            def walk(x,p):
                if x==m:
                    for pre in ((),(1<<b[0],)):
                        for post in ((),(1<<b[m],)):
                            Q = pre+p+post
                            if 9<=len(Q)<=11:
                                out[len(Q)].add(Q)
                    return
                if len(p)+m-x+2<9 or len(p)>=11:
                    return
                for y in range(x+1,m+1):
                    if (x,y) not in masks:
                        break
                    walk(y,p+(masks[x,y],))
            walk(0,())
    return {k:np.asarray(sorted(v),dtype=np.uint8) for k,v in out.items()}

pc = np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
sh = np.arange(8,dtype=np.uint8)
ids = np.random.default_rng(349).permutation(65536).astype(np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
red = np.bitwise_or.reduce

@cache(None)
def internal(s):
    if not s:
        return np.zeros(65536,np.uint8)
    bit = s&-s
    return internal(s-bit)|bits[bit.bit_length()-1]

def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

@cache(None)
def tests(s):
    v = internal(s)
    good = pc[v]>=3
    return (bitset(good),tuple(bitset(pc[v|(1<<c)]>=3) for c in range(4)),
            tuple(bitset(good | ((v&h)!=0)) for h in (0,4,8,12)))

def certifier(a):
    A = [tests(s) for s in a]
    @cache(None)
    def certified(pair3,pair2,single3,single2,single23):
        S = -1
        anchors = []
        for i,(plain,pts,reliable) in enumerate(A):
            b = 1<<i
            h = 2*bool(pair3&b)+bool(pair2&b)
            if h:
                S &= reliable[h]
            elif single23&b:
                anchors.append((a[i].bit_count(),(0,1),pts))
            elif single3&b:
                anchors.append((a[i].bit_count(),(0,1,2),pts))
            elif single2&b:
                anchors.append((a[i].bit_count(),(0,1,3),pts))
            else:
                S &= plain
            if not S:
                return False
        anchors.sort(key=lambda t:(t[0],len(t[1])))
        def allrows(i,S):
            if not S:
                return False
            if i==len(anchors):
                return True
            _,allowed,pts = anchors[i]
            return all(allrows(i+1,S&pts[c]) for c in allowed)
        return allrows(0,S)
    return certified

cores = coregen()
assert len(cores)==359
left = defaultdict(Counter)
eligible = Counter()
for ci,(w,e) in enumerate(cores):
    a = adj(e)
    dg = np.array([s.bit_count() for s in a],dtype=np.uint8)
    cert = certifier(a)
    for k,P in patches(w).items():
        d = np.broadcast_to(dg,(len(P),8)).copy()
        for j in range(k):
            d += (P[:,j,None]>>sh)&1
        keep = (d>=3).all(axis=1)
        for j in (0,k-1):
            keep &= (pc[P[:,j]]!=1) | ((((P[:,j,None]>>sh)&1)!=0)&(d==3)).any(axis=1)
        Q = P[keep]
        eligible[k] += len(Q)
        if not len(Q):
            continue
        pair = red(Q&np.roll(Q,-1,axis=1),axis=1)
        single = red(Q,axis=1)&~pair
        key = pair.astype(np.uint16)|(single.astype(np.uint16)<<8)
        u,inv = np.unique(key,return_inverse=True)
        Q = Q[~np.array([cert(int(z)&255,0,int(z)>>8,0,0) for z in u],bool)[inv]]
        for s,t in sorted(I.combinations(range(k),2),key=lambda p:abs(k-2*(p[1]-p[0]))):
            if not len(Q):
                break
            edges = Q&np.roll(Q,-1,axis=1)
            p3 = red(edges[:,s:t],axis=1)
            p2 = red(edges[:,t:],axis=1)
            if s:
                p2 |= red(edges[:,:s],axis=1)
            no = ~(p3|p2)
            v23 = no&(Q[:,s]|Q[:,t])
            v3 = (no&~v23)&red(Q[:,s:t+1],axis=1)
            v2 = (no&~(v23|v3))&red(Q,axis=1)
            sig = np.stack((p3,p2,v3,v2,v23),axis=1)
            u,inv = np.unique(sig.view("V5").ravel(),return_inverse=True)
            Q = Q[~np.array([cert(*z.tobytes()) for z in u],bool)[inv]]
        for q in Q:
            p = tuple(map(int,q))
            key = min(v[i:]+v[:i] for v in (p,p[::-1]) for i in range(k))
            left[k][ci,key] += 1
    cert.cache_clear()

print("width, eligible, initial misses, cyclic representatives",
      [(k,eligible[k],sum(C.values()),len(C)) for k,C in sorted(left.items())],flush=True)
assert [sum(left[k].values()) for k in (9,10,11)] == [1027,233,20]
patches.cache_clear()

def words(k):
    def rec(w,h):
        if len(w)==k:
            yield w
            return
        for c in range(min(4,h+2)):
            if (w and c==w[-1]) or (len(w)==k-1 and c==w[0]):
                continue
            yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

@cache(None)
def alltest(s):
    M = pc[internal(s)[None,:]|np.arange(16,dtype=np.uint8)[:,None]]>=3
    B = np.packbits(M,axis=1,bitorder="little")
    V = B.view("<u8")
    return (s.bit_count()+pc[:16]>=3,V[:,0].copy(),V[:,1:16].copy(),
            tuple(int.from_bytes(x.tobytes(),"little") for x in B))

def exactbad(a,p,E):
    ys = [sum((s>>i&1)<<j for j,s in enumerate(p)) for i in range(8)]
    A = [(alltest(s),E[y]) for s,y in zip(a,ys)]
    poss = np.ones(E.shape[1],bool)
    quick = np.full(E.shape[1],np.iinfo(np.uint64).max,dtype=np.uint64)
    for (ok,v,_,_),x in A:
        poss &= ok[x]
        quick &= v[x]
    bad = ~poss
    jj, = np.nonzero(poss & (quick==0))
    mid = np.full((len(jj),15),np.iinfo(np.uint64).max,dtype=np.uint64)
    for (_,_,v,_),x in A:
        mid &= v[x[jj]]
    for j in jj[~np.any(mid,axis=1)]:
        S = -1
        for (_,_,_,v),x in A:
            S &= v[x[j]]
            if not S:
                bad[j] = True
                break
    return bitset(bad)

@cache(None)
def maxparts(r):
    quads = tuple(I.combinations(range(r),4))
    leaves,visited = set(),set()
    def grow(p):
        if p in visited:
            return
        visited.add(p)
        changes = False
        for a,b in I.combinations(sorted(set(p)),2):
            if (p.index(a)-p.index(b))%2:
                continue
            q = canon(tuple(a if c==b else c for c in p))
            if any(q[i]==q[h] and q[j]==q[l] and q[i]!=q[j] for i,j,h,l in quads):
                continue
            changes = True
            grow(q)
        if not changes:
            leaves.add(p)
    grow(tuple(range(r)))
    return tuple(leaves)

for k,C in sorted(left.items()):
    W = tuple(words(k))
    idx = {w:i for i,w in enumerate(W)}
    V = np.array(W,np.uint8).T
    E = np.zeros((1<<k,len(W)),np.uint8)
    for j in range(k):
        E[1<<j:2<<j] = E[:1<<j] | (1<<V[j])
    freq,ex = Counter(),{}
    for (ci,p),n in C.items():
        b = exactbad(adj(cores[ci][1]),p,E)
        freq[b] += n
        ex.setdefault(b,(ci,p))

    @cache(None)
    def swaps(j,delta):
        w = W[j]
        typ = tuple(min(c,c^delta) for c in w)
        runs = []
        for i,t in enumerate(typ):
            if not i or typ[i-1]!=t:
                runs.append([])
            runs[-1].append(i)
        if len(runs)>1 and typ[0]==typ[-1]:
            runs[0] += runs.pop()
        opts = set()
        for p in maxparts(len(runs)):
            blocks = [tuple(i for h,x in enumerate(p) if x==b for i in runs[h]) for b in sorted(set(p))]
            S = 0
            for z in range(1<<(len(blocks)-1)):
                v = list(w)
                for h,block in enumerate(blocks[:-1]):
                    if z>>h&1:
                        for i in block:
                            v[i] ^= delta
                S |= 1<<idx[canon(v)]
            opts.add(S)
        return opts

    def peel(S):
        rounds = 0
        while True:
            t,remain = S,S
            while remain:
                bit = remain&-remain
                remain -= bit
                j = bit.bit_length()-1
                if any(not any(o&S==o for o in swaps(j,d)) for d in (1,2,3)):
                    t ^= bit
            if t==S:
                return S,rounds
            S=t
            rounds+=1

    def arc(s,t):
        return sum(1<<((s+i)%k) for i in range((t-s)%k+1))

    # Fully marked disk caps with one hub, two adjacent hubs, or a hub
    # triangle. Each hub avoids its closed arc; Hall is exact for its color.
    caps = []
    for h in (1,2,3):
        D = {}
        for cuts in ([(0,)] if h==1 else I.combinations(range(k),h)):
            av = ([15^E[-1]] if h==1 else
                  [15^E[arc(s,t)] for s,t in zip(cuts,cuts[1:]+cuts[:1])])
            ok = np.ones(len(W),bool)
            for l in range(1,h+1):
                for sub in I.combinations(av,l):
                    ok &= pc[red(sub)]>=l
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
        g,r = peel(b)
        if not g:
            stages["peeled empty",0] += n
            continue
        sep = next((h for h,D in enumerate(caps,1) if any(not R&g for R in D)),0)
        stages["fixed",sep] += n
        if not sep:
            misses.append((ex[b],g,r,n))
            for h,D in enumerate(caps,1):
                for R,cuts in D.items():
                    if R&g==R:
                        hits.append((ex[b],h,cuts,R.bit_count()))
    print("width",k,"cycle rows",len(W),"distinct exact bad sets",len(freq),
          "cap relations by hub count",list(map(len,caps)),"certificates",sorted(stages.items()),
          "unseparated sets/weight",len(misses),sum(x[-1] for x in misses),
          "contained cap hits",hits[:3],"seconds",round(time.monotonic()-start,1),flush=True)
    for (ci,p),g,r,n in misses[:3]:
        print("miss: core,walk/edges,masks,fixed size,rounds,weight",
              ci,cores[ci],p,g.bit_count(),r,n,flush=True)
    swaps.cache_clear()
```
