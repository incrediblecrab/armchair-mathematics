```python
from collections import Counter
from itertools import combinations_with_replacement, product
from functools import lru_cache
from math import gcd
import numpy as np

# Enumerate realizable fiber sizes: a partial fiber has BETWEEN 1 and
# h-1 points. The failed assertion in turn 5 used only the lower bound.
shapes = []
for h in range(2, 10):
    for F in range(1, 1 + 9//h):
        for u in range(4):
            if F + u < 5:
                continue
            for L in combinations_with_replacement(range(1, h), u):
                if h*F + sum(L) == 9:
                    shapes.append((h, F, L))
assert shapes == [(2,3,(1,1,1)), (2,4,(1,)), (3,2,(1,1,1))]
print("remaining full-fiber templates:", shapes, flush=True)

# For E=occupied fibers and P=full fibers, parity supports of compatible
# omissions have union in a translate of E. Given a fixed parity vector,
# two omissions agree on every singleton or empty fiber of their common
# host. Each of the h-1 retained bitplanes therefore has XOR supported
# in a translate of P. Parity and those planes recover the omission.
for h in (2, 3):
    checked = 0
    for H,X,Y in product(range(1<<h), repeat=3):
        if H.bit_count() not in (0,1,h) or (X|Y)&~H:
            continue
        if (X.bit_count()-Y.bit_count()) % 2:
            continue
        assert X == Y or H.bit_count() == h
        checked += 1
    assert len({(x.bit_count()%2, x%2**(h-1)) for x in range(1<<h)}) == 1<<h
    print("equal-parity local cases:",h,checked)

# Coordinate down-compression preserves XOR containment in any downset:
# holding the other coordinates fixed, each new XOR bit is bounded by an
# old XOR bit. In the final downfamily X\Y and Y occur, with XOR X union Y.
for A,B in product(range(1,4),repeat=2):
    a,b = [[i for i in (0,1) if M>>i & 1] for M in (A,B)]
    assert max(x^y for x in range(len(a)) for y in range(len(b))) <= max(x^y for x in a for y in b)
for h,F,L in shapes:
    e = F+len(L)
    print("needed quotient bounds (|E|,|P|); product:",(e,F),2**e*(2**F)**(h-1))

# Audit the quotient claim alpha(D)<=2^d for d<=6 outside the supplied
# small-order sweep. Without an included pair there are at most
# 1+|D-D| <= d(d-1)+2 members after anchoring. Otherwise an included
# pair in a strict winner has >=3 distinct hosts, hence its difference
# gives overlap >=3. There are at most d-3 partial runs in this step.
exceptions = []
for d in range(2,7):
    assert d*(d-1)+2 <= 2**d
    for h in range(2,d+1):
        for F in range(1,1+d//h):
            for r in range(max(0,d-3)+1):
                if F+r<4:
                    continue
                for L in combinations_with_replacement(range(1,h),r):
                    if h*F+sum(L)==d:
                        exceptions.append((d,h,F,L))
assert exceptions == [(6,2,2,(1,1)),(6,3,1,(1,1,1))]
print("recursive exceptions, reducing to quotient sizes <=4:",exceptions,flush=True)

def rows(P,k):
    V = {tuple(map(sum,zip(*t))) for t in combinations_with_replacement(P,k)}
    return sorted({tuple(a-b for a,b in zip(u,v)) for u in V for v in V if u>v})

def detbound(P,r):
    V = np.array(rows(P,1),dtype=np.int64)
    if r==1:
        return 3*int(abs(V).max())
    if r==2:
        return 9*int(abs(V[:,0,None]*V[None,:,1]-V[:,1,None]*V[None,:,0]).max())
    cross = np.cross(V[:,None,:],V[None,:,:]).reshape(-1,3)
    return 27*int(abs(cross@V.T).max())

def core(n,D):
    d = len(D)
    if len(set(D))!=d:
        return -1
    N = 1<<d
    labeled,ids,W = [],{},{}
    for b in D:
        ls = [0]
        for x in D:
            bit = 1<<((x-b)%n)
            ls += [a|bit for a in ls]
        labeled.append(ls)
        hi = ids.setdefault(ls[-1],len(ids))
        for z in ls:
            W[z] = W.get(z,0) | 1<<hi
    witnesses = [0]+[W[labeled[(s&-s).bit_length()-1][s]] for s in range(1,N)]
    live = {0}|{s for s in range(1,N) if witnesses[s].bit_count()>=3}
    while any(s.bit_count()>=2 for s in live):
        buckets = [set() for _ in ids]
        for ls in labeled:
            buckets[ids[ls[-1]]].update(ls[s] for s in live)
        lens = {w:len(set().union(*(buckets[i] for i in range(len(ids)) if w>>i&1)))
                for w in {witnesses[s] for s in live if s}}
        new = {0}|{s for s in live if s and lens[witnesses[s]]>N}
        if new==live:
            return len(live)
        live = new
    return 0

def census(L):
    r,d = len(L),sum(L)
    P = [(a,)+tuple(int(i==b) for b in range(1,r))
         for i,l in enumerate(L) for a in range(l)]
    N = detbound(P,r)
    cache,stats,examples = {},Counter(),{}
    if N<=24:
        return N,stats,0,examples
    R = rows(P,2)
    nw = (len(R)+63)//64
    parts = {}
    for i,(a,*t) in enumerate(R):
        parts.setdefault(tuple(t),[]).append((a,i//64,np.uint64(1<<(i%64))))
    for n in range(25,N+1):
        axes = np.indices((n,)*(r-1),dtype=np.int32).reshape(r-1,-1)
        M = axes.shape[1]
        qs = [q for q in range(1,3**(r-1)+1) if n%q==0]
        boxes = {q:np.zeros((M,nw),dtype=np.uint64) for q in qs}
        for t,items in parts.items():
            val = (np.array(t,dtype=np.int32)@axes)%n
            perm = np.argsort(val,kind="stable")
            cut = np.searchsorted(val[perm],range(n+1))
            for q,box in boxes.items():
                for a,j,bit in items:
                    v = (-a*q)%n
                    box[perm[cut[v]:cut[v+1]],j] |= bit
        for q,box in boxes.items():
            ok = np.full(M,q,dtype=np.int32)
            for axis in axes:
                ok = np.gcd(ok,axis)
            ix = np.flatnonzero(ok==1)
            vs = box.view(dtype=np.dtype((np.void,nw*8))).ravel()
            vals,first,cnts = np.unique(vs[ix],return_index=True,return_counts=True)
            for sig,idx,count in zip(vals,ix[first],cnts):
                key = bytes(sig)
                if key not in cache:
                    args = (q,)+tuple(map(int,axes[:,idx]))
                    D = tuple(sum(a*b for a,b in zip(p,args))%n for p in P)
                    cache[key] = core(n,D)
                    if cache[key]>0:
                        examples[key] = [n,D,cache[key],0]
                res = cache[key]
                stats[res] += int(count)
                if res>0:
                    examples[key][-1] += int(count)
    return N,stats,len(cache),examples

for d in range(3,7):
    total = Counter()
    for r in range(1,4):
        for t in combinations_with_replacement(range(1,d+1),r):
            if sum(t)!=d or max(t)==1:
                continue
            L = t[::-1]
            N,stats,nsig,ex = census(L)
            total.update(stats)
            print("quotient runs",L,"max compressed order",N,"pair signatures",nsig,
                  "models (-1 collision,0 excluded,>0 live)",dict(stats),
                  "positive signatures",len(ex),"first examples",list(ex.values())[:6],flush=True)
    print("quotient size",d,"total",dict(total),flush=True)
```
