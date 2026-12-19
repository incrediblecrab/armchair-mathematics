```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd
import numpy as np

# Remaining nine-point templates: h is the step order, F the number of
# full step-cosets, and u the number of other occupied cosets. Since
# u <= 3, F+u >= 5 and h*F+u <= 9 force all partial cosets to be singletons.
shapes = [(h,F,u) for h in range(2,10) for F in range(1,10)
          for u in range(4) if F+u >= 5 and h*F+u <= 9]
assert all(h*F+u == 9 for h,F,u in shapes)
print("remaining (step order,full fibers,singleton fibers):",shapes)

# Direct bound: project an omission to its parity in each fiber. Its
# parity support and its partner's lie in one translate of E (all
# occupied quotient positions). Within a fixed parity class, project
# onto each of h-1 bitplanes separately. For any compatible pair, each
# bitplane difference is supported on the SAME translate of P (the full
# quotient positions): singleton fibers agree if their parities agree.
# Parity and the h-1 bitplanes determine the original omission.
for h in (2,3):
    checked = 0
    for H in range(1<<h):
        if H.bit_count() not in (0,1,h):
            continue
        for X,Y in product(range(1<<h),repeat=2):
            if (X|Y)&~H or ((X.bit_count()^Y.bit_count())&1):
                continue
            assert X == Y or H.bit_count() == h
            checked += 1
    assert len({(X.bit_count()%2,X&((1<<(h-1))-1)) for X in range(1<<h)}) == 1<<h
    print("local equal-parity checks",h,checked)

# Coordinate down-compression takes a difference-anticode for a downset
# K to another one of the same size. This exhaustive two-slice check
# verifies the only local implication needed: each new XOR bit is <= an
# old XOR bit for the same two residual words. In the final downfamily,
# X\Y and Y occur, so X union Y lies in K. Thus each bitplane has size
# <= alpha(P) and the original size is <= alpha(E)*alpha(P)**(h-1).
for A,B in product(range(1,4),repeat=2):
    a,b = [[i for i in (0,1) if M>>i&1] for M in (A,B)]
    old = max(x^y for x in a for y in b)
    assert all((x^y)<=old for x in range(len(a)) for y in range(len(b)))
for h,F,u in shapes:
    print("quotient complement sizes",F+u,F,"target product",(1<<(F+u))*(1<<F)**(h-1))

# Independently audit the needed quotient bounds (d<=6), rather than
# merely importing the earlier small-complement searches. A strict
# winner needs an included pair: with only singletons its size is at
# most 1+|D-D| <= d(d-1)+2 <= 2^d. By the supplied two-host bound,
# that pair has >=3 distinct hosts. Its difference gives an order-h
# step with overlap >=3. Decomposing along this step gives <=d-3
# non-full runs. If full and non-full runs together number >=4, the
# only possibilities for d<=6 are (2,2,1,1) and (3,1,1,1), where the
# larger runs are full. The parity bound above then reduces to d<=4.
exceptional = set()
for d in range(2,7):
    for h in range(2,d+1):
        for F in range(1,d//h+1):
            for r in range(max(0,d-3)+1):
                if F+r<4:
                    continue
                for L in combinations_with_replacement(range(1,h),r):
                    if h*F+sum(L)==d:
                        exceptional.add((d,h,F,L))
print("recursive quotient exceptions",sorted(exceptional))
assert exceptional == {(6,2,2,(1,1)),(6,3,1,(1,1,1))}

def rows(P,k):
    S = {tuple(map(sum,zip(*t))) for t in combinations_with_replacement(P,k)}
    return sorted({tuple(a-b for a,b in zip(u,v)) for u in S for v in S if u>v})

def detbound(P,r):
    V = np.array(rows(P,1),dtype=np.int64)
    if r==1:
        return 3*int(abs(V).max())
    if r==2:
        return 9*int(abs(V[:,0,None]*V[None,:,1]-V[:,1,None]*V[None,:,0]).max())
    C = np.cross(V[:,None,:],V[None,:,:]).reshape(-1,3)
    return 27*int(abs(C@V.T).max())

def core(n,D):
    d = len(D)
    if len(set(D)) != d:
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
