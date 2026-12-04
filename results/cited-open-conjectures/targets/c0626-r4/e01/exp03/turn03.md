```python
from itertools import product, combinations_with_replacement as cwr
from functools import lru_cache
from collections import Counter
import numpy as np
import time

# Remove disjoint triples of equal letters. A witness using the remaining
# terms and any number of whole triples works for every placement of those
# triples. Only holes in this relaxed search need a placement-specific check.
r,T,W = 7,15,16
types = list(product(range(3),repeat=3))
mass = list(map(sum,types))
opts = []
for a,b,c in types:
    rows = [set() for _ in range(3)]
    for p,q,u in product(range(a+1),range(b+1),range(c+1)):
        rows[(p-q-u)%3].add((p+q+u,u%3))
    opts.append(rows)

@lru_cache(12000)
def half(ids,t,right,marked):
    if not ids:
        return np.array([[1<<T if right else 1,0,0]],dtype=np.uint16)
    old=half(ids[:-1],t,right,marked)
    out=np.zeros((3 if marked else 1,len(old),3),dtype=np.uint16)
    for h in range(len(out)):
        for length,z in opts[ids[-1]][(-t-h)%3]:
            for j in range(3):
                x=old[:,(j-z)%3]
                out[h,:,j] |= (x>>length if right else x<<length)
    return out.reshape(-1,3)

@lru_cache(5000)
def signature(ids,right,marked):
    out=[]
    for t in range(3):
        p=half(ids,t,right,marked).astype(np.uint64)
        i,j,k=[(t-z)%3 if right else z for z in range(3)]
        out.append(p[:,i] | (p[:,j]<<W) | (p[:,k]<<(2*W)))
    return np.array(out)

lane=np.uint64(sum(((1<<W)-1)<<(W*j) for j in range(3)))
def move(x,n):
    keep=np.uint64(sum(((1<<(W-n))-1)<<(W*j) for j in range(3)))
    return (x & keep)<<n

def enlarged(x,d,e):
    y=move(x,e)
    for _ in range(d):
        y |= move(y,3)
    return y

start=time.monotonic()
rights=list(cwr(range(27),4))
bygroup={}
for i,ids in enumerate(rights):
    bygroup.setdefault(sum(mass[k] for k in ids),[]).append(i)
# Within each mass group the first id is nondecreasing.
R={}
for m,ii in bygroup.items():
    raw=np.array([signature(rights[i],True,False)[:,0] for i in ii])
    first=np.array([rights[i][0] for i in ii])
    R[m]=(np.array(ii),np.searchsorted(first,np.arange(27)),raw)
print("right masks ready",round(time.monotonic()-start,1),flush=True)

checked=Counter(); survivors=Counter(); holes=Counter(); holepairs=Counter()
mins={}; samples={}; timedout=False
for it,left in enumerate(cwr(range(27),3)):
    m=sum(mass[k] for k in left)
    L=signature(left,False,False)[:,0]
    for d in range(10):
        group=R.get(4*r-3*d-m)
        if group is None: continue
        ii,starts,raw=group
        j=starts[left[-1]]
        checked[d]+=len(ii)-j
        if d>=T//3 or j==len(ii): continue
        x=enlarged(L,d,0)
        passed=ii[j:][~np.any(raw[j:] & x,axis=1)]
        survivors[d]+=len(passed)
        if not len(passed): continue
        p=enlarged(signature(left,False,True),d,1)
        for i in passed:
            right=rights[i]
            q=signature(right,True,True)
            hit=np.zeros((27,81),dtype=bool)
            for a,b in zip(p,q):
                hit |= (a[:,None] & b)!=0
                if hit.all(): break
            missing=hit.size-int(hit.sum())
            mins[d]=min(mins.get(d,hit.size),hit.size-missing)
            if missing:
                holes[d]+=1
                holepairs[d]+=missing
                if d not in samples:
                    u,v=map(int,np.argwhere(~hit)[0])
                    h=[u//3**j%3 for j in range(3)]+[v//3**j%3 for j in range(4)]
                    samples[d]=([types[j] for j in left+right],h)
                    print("residual hole",d,samples[d],flush=True)
    if it%50==0 and time.monotonic()-start>260:
        timedout=True
        break
print("complete",not timedout,"left triples processed",it+1,
      "residual histograms by number of removed triples",sorted(checked.items()),
      "unmarked survivors",sorted(survivors.items()),
      "minimum mark coverage",sorted(mins.items()),
      "histograms with holes",sorted(holes.items()),
      "missing marked pairs",sorted(holepairs.items()),"seconds",round(time.monotonic()-start,1))
```
