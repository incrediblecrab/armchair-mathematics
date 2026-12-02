```python
import itertools as I
from functools import lru_cache
from collections import Counter, defaultdict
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

@lru_cache(20)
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
                s |= 1<<b[y]; masks[x,y] = s
        for m in range(7,L+1):
            if (m,L) not in masks: continue
            def walk(x,p):
                if x==m:
                    for pre in ((),(1<<b[0],)):
                        for post in ((),(1<<b[m],)):
                            Q = pre+p+post
                            if len(Q)>=9: out[len(Q)].add(Q)
                    return
                if len(p)+m-x+2<9: return
                for y in range(x+1,m+1):
                    if (x,y) not in masks: break
                    walk(y,p+(masks[x,y],))
            walk(0,())
    return {k:np.asarray(sorted(v),dtype=np.uint8) for k,v in out.items()}

pc = np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
sh = np.arange(8,dtype=np.uint8)
ids = np.arange(65536,dtype=np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
@lru_cache(None)
def internal(s):
    if not s: return np.zeros(65536,np.uint8)
    bit = s&-s
    return internal(s-bit)|bits[bit.bit_length()-1]
def bitset(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
@lru_cache(None)
def tests(s):
    v = internal(s)
    good = pc[v]>=3
    return (bitset(good),
            tuple(bitset(pc[v|(1<<c)]>=3) for c in range(4)),
            tuple(bitset(good | ((v&h)!=0)) for h in (0,4,8,12)))

def certifier(a):
    A = [tests(s) for s in a]
    # One hub has color 3, or two adjacent hubs have colors 3 and 2.
    # A reliable pair consists of consecutive terminals adjacent to the
    # same hub. Their colors differ and both avoid the hub's color.
    @lru_cache(None)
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
            if not S: return False
        anchors.sort(key=lambda t:(t[0],len(t[1])))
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
unresolved = []
red = np.bitwise_or.reduce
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
        if not len(Q): continue
        pair = red(Q&np.roll(Q,-1,axis=1),axis=1)
        single = red(Q,axis=1)&~pair
        key = pair.astype(np.uint16)|(single.astype(np.uint16)<<8)
        u,inv = np.unique(key,return_inverse=True)
        passed = np.array([cert(int(z)&255,0,int(z)>>8,0,0) for z in u],bool)[inv]
        H = counts[k]
        H["eligible"] += len(Q)
        H["cores"] += 1
        H["wheel_disjoint"] += int(passed.sum())
        if not passed.all():
            unresolved.append((ci,k,Q[~passed].copy()))
    cert.cache_clear()
print("all thin widths above eight; wheel certificates imply exact zero bad rows in the wheel relation")
for k,H in sorted(counts.items()):
    print(k,dict(H),flush=True)
print("phase 1 seconds",round(time.monotonic()-start,1),flush=True)
patches.cache_clear()

# Exact, sufficient disjointness certificates for larger widths. No artificial
# anchor constraint is imposed on the exterior: test all values independently.
leftmost = {}
for ci,items in I.groupby(unresolved,key=lambda t:t[0]):
    a = adj(cores[ci][1])
    cert = certifier(a)
    for _,k,Q in items:
        H = counts[k]
        H["split_tested"] += len(Q)
        initial = len(Q)
        cuts = sorted(I.combinations(range(k),2),key=lambda p:abs(k-2*(p[1]-p[0])))
        for s,t in cuts:
            if not len(Q): break
            edges = Q&np.roll(Q,-1,axis=1)
            p3 = red(edges[:,s:t],axis=1)
            p2 = red(edges[:,t:],axis=1)
            if s: p2 |= red(edges[:,:s],axis=1)
            no = ~(p3|p2)
            v23 = no&(Q[:,s]|Q[:,t])
            v3 = (no&~v23)&red(Q[:,s:t+1],axis=1)
            v2 = (no&~(v23|v3))&red(Q,axis=1)
            sig = np.stack((p3,p2,v3,v2,v23),axis=1)
            u,inv = np.unique(sig.view("V5").ravel(),return_inverse=True)
            passed = np.array([cert(*z.tobytes()) for z in u],bool)[inv]
            Q = Q[~passed]
        H["split_disjoint"] += initial-len(Q)
        if len(Q):
            leftmost.setdefault(k,(ci,cores[ci],tuple(map(int,Q[0]))))
    cert.cache_clear()
    if time.monotonic()-start>243:
        print("split phase stopped after core index",ci,flush=True)
        break
print("k eligible wheel_disjoint split_tested split_disjoint not_certified")
for k,H in sorted(counts.items()):
    rem = H["eligible"]-H["wheel_disjoint"]-H["split_disjoint"]
    print(k,H["eligible"],H["wheel_disjoint"],H["split_tested"],H["split_disjoint"],rem,
          "first actually tested miss",leftmost.get(k),flush=True)
print("seconds",round(time.monotonic()-start,1))
```
