```python
from itertools import product, combinations_with_replacement as cwr
from functools import lru_cache
from collections import Counter
import numpy as np
import time

# Shared f, r=7. Six private sites, 28 unmarked letters, arbitrary mark.
# At each site e -> -e-f interchanges the first and fourth letter and
# the second and third. This fixes f and bijects the set of all marks.
start = time.monotonic()
types = [x for x in product(range(3), repeat=4) if x <= x[::-1]]
mass = list(map(sum, types))
opts = []
for counts in types:
    rows = [set() for _ in range(3)]
    for a,b,c,d in product(*(range(k+1) for k in counts)):
        rows[(a-b+c-d)%3].add((a+b+c+d, (c-d)%3))
    opts.append(rows)

T,W = 15,16
@lru_cache(12000)
def half(ids,right,marked):
    if not ids:
        return np.array([[1<<T if right else 1,0,0]],dtype=np.uint16)
    old = half(ids[:-1],right,marked)
    out = np.zeros((3 if marked else 1,len(old),3),dtype=np.uint16)
    for h in range(len(out)):
        for length,z in opts[ids[-1]][-h%3]:
            for j in range(3):
                x = old[:,(j-z)%3]
                out[h,:,j] |= x>>length if right else x<<length
    return out.reshape(-1,3)

@lru_cache(10000)
def signature(ids,right,marked):
    p = half(ids,right,marked).astype(np.uint64)
    def pack(i,j,k):
        return p[:,i] | (p[:,j]<<W) | (p[:,k]<<(2*W))
    if not right:
        return pack(0,1,2)
    return np.array([pack(t,(t-1)%3,(t-2)%3) for t in range(3 if marked else 1)])

def move(x,n):
    keep=np.uint64(sum(((1<<(W-n))-1)<<(W*j) for j in range(3)))
    return (x & keep)<<n

def enlarged(x,d,e):
    y=move(x,e)
    for _ in range(d):
        y |= move(y,3)
    return y

halves=list(cwr(range(len(types)),3))
bygroup={}
for i,ids in enumerate(halves):
    bygroup.setdefault(sum(mass[k] for k in ids),[]).append(i)
R={}
for m,ii in bygroup.items():
    first=np.array([halves[i][0] for i in ii])
    raw=np.array([signature(halves[i],True,False)[0,0] for i in ii])
    R[m]=(np.array(ii),np.searchsorted(first,np.arange(len(types))),raw)

checked=Counter(); survivors=Counter(); holes=Counter(); minhit={}
examples=[]; complete=True
for idx,left in enumerate(halves):
    m=sum(mass[k] for k in left)
    L=signature(left,False,False)[0]
    for d in range(10):
        group=R.get(28-3*d-m)
        if group is None: continue
        ii,starts,raw=group
        j=starts[left[-1]]
        checked[d]+=len(ii)-j
        if d>=5 or j==len(ii): continue
        passed=ii[j:][(raw[j:] & enlarged(L,d,0))==0]
        survivors[d]+=len(passed)
        if not len(passed): continue
        p=enlarged(signature(left,False,True),d,1)
        for i in passed:
            right=halves[i]
            q=signature(right,True,True)
            hit=(p[None,:,None] & q[:,None,:])!=0
            reached=int(hit.sum())
            minhit[d]=min(minhit.get(d,2187),reached)
            if reached<2187:
                holes[d]+=2187-reached
                if len(examples)<4:
                    t,u,v=map(int,np.argwhere(~hit)[0])
                    h=tuple(u//3**j%3 for j in range(3))+tuple(v//3**j%3 for j in range(3))+((-t)%3,)
                    examples.append((d,[types[k] for k in left+right],h))
    if idx%100==0 and time.monotonic()-start>245:
        complete=False
        break
print("shared-f complete",complete,"types",len(types),"left halves",idx+1,
      "residual histograms by removed triples",sorted(checked.items()),
      "unmarked survivors",sorted(survivors.items()),
      "minimum mark coverage",sorted(minhit.items()),
      "missing pairs in the whole-triples-only test",sorted(holes.items()),
      "examples",examples,"seconds",round(time.monotonic()-start,1))
```
