```python
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
import math
import time
import numpy as np

start = time.monotonic()
names = "L0 L1 L2 R0 R1 R2 X1 X2".split()
ids = (0,1,2,4,5,6,8,9)
bf = np.zeros((11,11),dtype=bool)
for i,j in ([(i,4+j) for i in range(4) for j in range(4) if i!=j or i==0]
            + [(7+i,j) for i in (1,2,3) for j in (i,4+i)] + [(8,9),(9,10)]):
    bf[i,j] = bf[j,i] = True
B = bf[np.ix_(ids,ids)]
R = ~B
def ranks(pool):
    x = np.asarray(pool,dtype=np.uint8)
    l = np.ones_like(x)
    h = l.copy()
    for d in range(1,x.shape[1]):
        q = R[x[:,:-d],x[:,d:]]
        a = (h[:,d:]+1)*q
        b = (l[:,:-d]+1)*q
        np.maximum(l[:,:-d],a,out=l[:,:-d])
        np.maximum(h[:,d:],b,out=h[:,d:])
    return np.column_stack((l.max(1),h.max(1)))

autos = [p for p in permutations(range(8))
         if np.array_equal(B,B[np.ix_(p,p)])]
assert len(autos)==16
def orbit(base):
    s = set()
    for p in autos:
        x = tuple(p[i] for i in base)
        s.update((x,x[::-1]))
    return s

def expanded(base,c,gaps):
    out=[]
    for j,k in enumerate(gaps):
        out.extend([c]*k)
        if j<len(base):
            out.extend([base[j]]*9)
    return out

# A hereditary certificate: delete all but h unsplit large classes.
# Then reinsert each omitted label separately, allowing its nine vertices
# in up to five gaps. No layout on the full core can pass unless every
# omitted label separately has at least one viable allocation.
for h in (7,6,5,4):
    seen=set()
    reps=[]
    for base in permutations(range(8),h):
        if base not in seen:
            s=orbit(base)
            seen.update(s)
            reps.append((base,len(s)))
    hist=Counter()
    keep=[]
    for i in range(0,len(reps),192):
        u=reps[i:i+192]
        rr=ranks(np.repeat(np.asarray([b for b,m in u],dtype=np.uint8),9,axis=1))
        for (b,m),v in zip(u,rr.max(1).tolist()):
            hist[v]+=m
            if v<=30:
                keep.append((b,m))
    print("unsplit",h,"base max-rank histogram",sorted(hist.items()),
          "good orbits",len(keep),flush=True)
    alloc=[]
    for g in combinations_with_replacement(range(h+1),9):
        if len(set(g))<=5:
            alloc.append(tuple(g.count(i) for i in range(h+1)))
    A=np.asarray(alloc,dtype=np.uint8)
    # Determine single-gap capacities by batched binary search. This only
    # discards allocations containing an explicitly bad smaller subword.
    cache={}
    def canon_marked(b,c):
        return min((tuple(p[i] for i in v),p[c])
                   for p in autos for v in (b,b[::-1]))
    def find_one(b,c):
        # Prefer unsplit and two-piece witnesses before computing capacities.
        for pieces in (1,2):
            ii=np.flatnonzero(np.count_nonzero(A,axis=1)==pieces)
            for k in range(0,len(ii),192):
                jj=ii[k:k+192]
                rr=ranks([expanded(b,c,alloc[j]) for j in jj])
                ok=np.flatnonzero(rr.max(1)<=30)
                if len(ok):
                    return alloc[jj[ok[0]]]
        caps=[]
        for gap in range(h+1):
            lo,hi=0,10
            while hi-lo>1:
                mid=(lo+hi)//2
                q=[0]*(h+1)
                q[gap]=mid
                if max(ranks([expanded(b,c,q)])[0])<=30:
                    lo=mid
                else:
                    hi=mid
            caps.append(lo)
        ii=np.flatnonzero(np.all(A<=caps,axis=1)&(np.count_nonzero(A,axis=1)>=3))
        for k in range(0,len(ii),192):
            jj=ii[k:k+192]
            rr=ranks([expanded(b,c,alloc[j]) for j in jj])
            ok=np.flatnonzero(rr.max(1)<=30)
            if len(ok):
                return alloc[jj[ok[0]]]
        return None
    good=[]
    count=0
    for b,m in keep:
        if time.monotonic()-start>200:
            break
        count+=m
        for c in set(range(8))-set(b):
            tag=canon_marked(b,c)
            if tag not in cache:
                cache[tag]=find_one(*tag)
            if cache[tag] is None:
                break
        else:
            good.append((b,m))
    print("tested good-base orders",count,"of",sum(m for _,m in keep),
          "passing all individual insertions",sum(m for _,m in good),
          "orbits",len(good),"examples",[[names[i] for i in b] for b,m in good[:3]],flush=True)
    if time.monotonic()-start>200:
        break

# A cut obstruction independent of all within-side orders. Retain arbitrary
# subsets of prefix and suffix labels. In the bipartite rectangle, 29
# alternating nearest-edge peels leave the potential rectangle with 15
# rows and 14 columns removed (or 14 and 15). Every surviving red edge
# certifies a path of order 31. For fixed selected prefix labels, the
# strongest suffix choice includes precisely positive-contribution labels.
M=np.array([[int(bool(s&(1<<i))) for i in range(11)] for s in range(1,1<<11)],
           dtype=np.int16)
weights=np.array([9,9,9,1,9,9,9,1,9,9,1],dtype=np.int16)
def cut_excess(p):
    p=np.asarray(p,dtype=np.int16)
    q=weights-p
    left=M*p
    size=left.sum(1)
    rd=left@(~bf).astype(np.int16)
    best=(-10**9,None)
    for r,h in ((14,15),(15,14)):
        val=(np.maximum(rd-r,0)*q).sum(1)-h*(size-r)
        val[size<=r]=-10**8
        j=int(np.argmax(val))
        if val[j]>best[0]:
            best=(int(val[j]),(r,h,np.flatnonzero(M[j]).tolist(),
                                np.flatnonzero((rd[j]>r)&(q>0)).tolist()))
    return best
z=[(4,9),(7,1),(6,1),(5,1),(10,1),(5,5),(6,1),(5,2),(8,9),(9,9),
   (5,1),(6,7),(2,3),(0,3),(2,1),(0,2),(1,6),(2,4),(0,1),
   (2,1),(1,2),(0,1),(3,1),(1,1),(0,2)]
seed=[c for c,k in z for _ in range(k)]
def allcuts(word):
    p=np.zeros(11,dtype=np.int16)
    out=[]
    for k,c in enumerate(word,1):
        p[c]+=1
        if 15<=k<=60:
            e,cert=cut_excess(p)
            out.append((e,k,cert))
    return max(out,key=lambda a:a[0])
print("best rank-(35,35) word, largest rectangular violation",allcuts(seed),flush=True)
rng=np.random.default_rng(470034)
base=np.repeat(np.arange(11),weights)
vals=[allcuts(rng.permutation(base))[0] for _ in range(64)]
print("unrestricted random words, strongest cut-excess histogram:",sorted(Counter(vals).items()),
      "ruled out by one cut",sum(x>0 for x in vals),"of",len(vals),flush=True)
```
