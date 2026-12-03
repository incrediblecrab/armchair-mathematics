```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from math import prod
import numpy as np

# Test the three explicitly parameterized F_{s,l} in Corollary 4.5,
# including the 21-plane rank-five seed, and Example 5.3's signed-graphic C.
def mask(ids): return sum(1 << i for i in ids)

def polynomial(ds, roots=False):
    a = [1]
    for d in ds:
        f = [-d, 1] if roots else [1]*(d+1)
        b = [0]*(len(a)+len(f)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(f): b[i+j] += x*y
        a = b
    return tuple(a)

def catalogue(s,l):
    r = s+l+1
    A = []
    for i in range(s):
        A.append(tuple(int(k==i) for k in range(r)))
    for i,j in combinations(range(r),2):
        for e in (-1,1):
            if i>s and e==1: continue
            A.append(tuple(int(k==i)+e*int(k==j) for k in range(r)))
    return sorted(A)

def dot(a,x): return sum(i*j for i,j in zip(a,x))

def flats(A):
    r = len(A[0])
    ranks = {}
    # Intersection flats of B_r: x_i=0 or x_i=+/- a free variable.
    # A signed integer label identifies that variable, not a numeric value.
    def visit(x,k):
        if len(x)<r:
            for v in range(-k,k+2):
                visit(x+(v,),max(k,v))
            return
        f = 0
        for i,a in enumerate(A):
            coeff = [0]*(k+1)
            for u,v in zip(a,x):
                if v: coeff[abs(v)] += u*(1 if v>0 else -1)
            if not any(coeff): f |= 1<<i
        ranks[f] = min(ranks.get(f,r),r-k)
    visit((),0)
    return ranks

def partitions(A,ranks,ds):
    n=len(A); r=len(ds); E=(1<<n)-1
    L=sorted((f for f,k in ranks.items() if k==2),key=int.bit_count)
    candidates={}
    for d in set(ds):
        candidates[d]=[b for tr in combinations(range(n),d) if
                       all((t:=((b&f).bit_count()))<=1 or t==f.bit_count()-1
                           for b in [mask(tr)] for f in ())]
        # Actual candidate filter: a block meeting a line twice must take
        # all but one of its elements. Enumerate without storing transversals.
        candidates[d]=[]
        for tr in combinations(range(n),d):
            b=mask(tr)
            if all((t:=(b&f).bit_count())<=1 or t==f.bit_count()-1 for f in L):
                candidates[d].append(b)
    def walk(q,rest):
        k=len(q)
        if k==r:
            if all(any((f&b).bit_count()==1 for b in q)
                   and sum(bool(f&b) for b in q)<=j
                   for f,j in ranks.items() if j):
                yield q
            return
        for b in candidates[ds[k]]:
            if b&rest==b and (not k or ds[k]!=ds[k-1] or q[-1]<b):
                yield from walk(q+(b,),rest^b)
    yield from walk((),E)

def run(tag,A,ds):
    n=len(A); r=len(A[0]); E=(1<<n)-1
    ranks=flats(A); mu={}; chi=[0]*(r+1)
    for f in sorted(ranks):
        mu[f]=-sum(v for g,v in mu.items() if (g&f)==g) if f else 1
        chi[r-ranks[f]]+=mu[f]
    assert tuple(chi)==polynomial(ds,roots=True)
    # The characteristic polynomial fixes ds for every possible nice partition.
    T=set(); syms=[]
    pos={a:i for i,a in enumerate(A)}
    for perm in permutations(range(r)):
        for sig in product((-1,1),repeat=r):
            x=tuple((p+1)*s for p,s in zip(perm,sig))
            T.add(mask(i for i,a in enumerate(A) if dot(a,x)<0))
            permuted=[]; flip=0
            for i,a in enumerate(A):
                v=tuple(a[p]*s for p,s in zip(perm,sig))
                d=pos.get(v)
                if d is None:
                    d=pos.get(tuple(-k for k in v))
                    if d is None: break
                    flip |= 1<<d
                permuted.append(1<<d)
            else: syms.append((permuted,flip))
    assert len(T)==prod(d+1 for d in ds)
    canon={}
    for b in sorted(T):
        if b in canon: continue
        ids=[i for i in range(n) if b>>i&1]
        orb={sum(p[i] for i in ids)^f for p,f in syms}
        assert b==min(orb) and orb<=T
        for t in orb: canon[t]=b
    parts=list(partitions(A,ranks,ds))
    hs=sorted({b.bit_length()-1 for q in parts for b in q if b.bit_count()==1})
    S=np.array(sorted(T),dtype=np.uint32)
    pop=np.zeros(1<<n,dtype=np.uint8)
    for i in range(n):
        k=1<<i; pop[k:2*k]=pop[:k]+1
    Q=polynomial(ds[1:]); lc={}
    def lattice(b):
        b=canon[b]
        if b not in lc:
            M=S^b
            pres=np.zeros(1<<n,dtype=bool); pres[M]=True
            cl=np.full(1<<n,E,dtype=np.uint32); cl[M]=M
            for j in range(n):
                v=cl.reshape(-1,2,1<<j); v[:,0,:]&=v[:,1,:]
            lc[b]=all(pres[cl[np.bitwise_or.outer(M[i:i+48],M)]].all()
                      for i in range(0,len(M),48))
        return lc[b]
    rows=[]; survivors=[]
    for h in hs:
        side=S[(S&(1<<h))==0]
        one=[]
        for t in side:
            b=int(t)
            # [t^(n-1)]Q=1 forces the same-side mask E\{h};
            # its antipode is B with only bit h flipped.
            if (b^(1<<h)) not in T: continue
            if tuple(np.bincount(pop[side^b],minlength=n))==Q: one.append(b)
        common=[b for b in one if lattice(b)]
        rows.append((h,len(one),len(common)))
        if not common:
            survivors.append((h,one,[int(b) for b in side if lattice(int(b))]))
    print(tag,"planes/regions/partitions/distinguished pairs:",n,len(T),len(parts),len(hs),
          "profile:",dict(Counter((a,b) for h,a,b in rows)),flush=True)
    print("by h:",rows,"survivors:",survivors,flush=True)
    if survivors: print("normals:",A,"partitions:",parts,flush=True)

# Remove the unused comprehension above: there is no candidate block
# available until its transversal tuple has been converted to a mask.
# Use the same recursive exact-cover routine with that preliminary line omitted.
def partitions(A,ranks,ds):
    n=len(A); E=(1<<n)-1
    L=sorted((f for f,k in ranks.items() if k==2),key=int.bit_count)
    cand={}
    for d in set(ds):
        cand[d]=[]
        for tr in combinations(range(n),d):
            b=mask(tr)
            if all((t:=(b&f).bit_count())<=1 or t==f.bit_count()-1 for f in L):
                cand[d].append(b)
    def walk(q,rest):
        k=len(q)
        if k==len(ds):
            if all(any((f&b).bit_count()==1 for b in q)
                   and sum(bool(f&b) for b in q)<=j
                   for f,j in ranks.items() if j):
                yield q
            return
        for b in cand[ds[k]]:
            if b&rest==b and (not k or ds[k]!=ds[k-1] or q[-1]<b):
                yield from walk(q+(b,),rest^b)
    yield from walk((),E)

for s,l in ((1,2),(2,1),(2,2)):
    ds=tuple(sorted([2*i+1 for i in range(s)]+[2*s+i+1 for i in range(l)]+[2*s+l]))
    run(("F",s,l),catalogue(s,l),ds)
C=[(1,0,0,0),(1,-1,0,0),(1,1,0,0),(1,0,-1,0),(1,0,1,0),
   (0,1,-1,0),(0,1,1,0),(0,0,0,1),(1,0,0,-1),(1,0,0,1)]
run("Example 5.3 C",C,(1,3,3,3))
```
