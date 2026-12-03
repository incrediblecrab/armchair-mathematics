```python
from math import comb
from itertools import product
from collections import Counter
from shutil import which
from time import monotonic
import numpy as np
from sympy import primerange

n = 8199
m = n // 2
cuts = [n-int(p) for p in reversed(list(primerange(m+1, n+1)))]
print("compiled solver availability:", [(x, which(x)) for x in ("c++", "g++", "clang++")])
print("cuts around first 30-trit gap:", [r for r in cuts if 190 <= r <= 275])

# Independently finish the two branches with a constant prefix through the last cut.
W = [1]
for k in range(m):
    W.append(-W[-1]*(n-k)//(k+1))
V = [w*(n-2*k)**2 for k,w in enumerate(W)]
def exact_parts(a,b):
    return [(sum(x*y for x,y in zip(d,W[a:b])),
             sum(x*y for x,y in zip(d,V[a:b])), d)
            for d in product((-1,0,1), repeat=b-a)]
last = cuts[-1]
L = exact_parts(last+1,last+6)
R = exact_parts(last+6,m+1)
for base in (0,1):
    e,f = base*sum(W[:last+1]), base*sum(V[:last+1])
    counts = Counter()
    witnesses = []
    for u,v,dl in L:
        for x,y,dr in R:
            tail = dl+dr
            if base == 0 and next((z for z in tail if z),0) < 0:
                continue
            a,b = e+u+x, f+v+y
            counts[a==0,b==0] += 1
            if a==b==0:
                witnesses.append(tail)
    print("constant through", last, "value", base, "(E0=0,E2=0) counts", sorted(counts.items()),
          "joint-zero tails", witnesses, flush=True)

def modrows(r):
    p = n-r
    a = 1
    w = []
    for k in range(r+1):
        w.append((a, a*(r-2*k)**2 % p))
        if k != r:
            a = -a*(r-k)*pow(k+1,-1,p) % p
    return np.array(w,dtype=np.int32)

# The least significant base-3 digit is the earliest trit, encoded as trit+1.
def parts(w,p):
    u = np.zeros(1,dtype=np.int32)
    v = u.copy()
    for a,b in w:
        u = np.concatenate(((u-a)%p,u,(u+a)%p))
        v = np.concatenate(((v-b)%p,v,(v+b)%p))
    return u,v

def decode(ids,g):
    ids = np.asarray(ids).copy()
    out = np.empty((len(ids),g),np.int8)
    for k in range(g):
        out[:,k] = (ids%3).astype(np.int8)-1
        ids //= 3
    return out

# Turn 1 exhaustively obtained exactly these two parents at 52.
front = np.repeat(np.array([[0],[1]],dtype=np.int8),53,axis=1)
start = monotonic()
for r in (r for r in cuts if 52 < r <= 206):
    p = n-r
    t = front.shape[1]
    g = r+1-t
    w = modrows(r)
    N = len(front)
    # Choose the split balancing table generation and total probes.
    h = min(range(min(g,13)+1), key=lambda h: 3**h + N*3**(g-h))
    if N*3**(g-h) > 160_000_000 or 3**(g-h) > 2_000_000:
        print("work guard before",r,"parents",N,"gap",g,flush=True)
        break
    u,v = parts(w[r+1-h:],p)
    keys = u*p+v
    perm = np.argsort(keys,kind="stable").astype(np.int32)
    keys = keys[perm]
    lu,lv = parts(w[t:r+1-h],p)
    # A small exact occupancy bitmap avoids most sorted-table lookups.
    bitmap = np.zeros((p*p+7)//8,dtype=np.uint8)
    np.bitwise_or.at(bitmap,keys>>3,(1<<(keys&7)).astype(np.uint8))
    parent_res = (front @ w[:t]) % p
    chunks = []
    total = 0
    batch = max(1,200_000//len(lu))
    for a in range(0,N,batch):
        uv = parent_res[a:a+batch]
        targets = (((-uv[:,0,None]-lu)%p)*p + ((-uv[:,1,None]-lv)%p)).ravel()
        i = np.flatnonzero((bitmap[targets>>3]>>(targets&7))&1)
        if not len(i):
            continue
        lo = np.searchsorted(keys,targets[i],side="left")
        hi = np.searchsorted(keys,targets[i],side="right")
        num = hi-lo
        assert np.all(num>0)
        if int(num.sum())+total > 400_000:
            break
        pos = np.repeat(lo,num)+np.arange(num.sum())-np.repeat(np.cumsum(num)-num,num)
        i = np.repeat(i,num)
        ds = np.column_stack((front[a+i//len(lu)],decode(i%len(lu),g-h),decode(perm[pos],h)))
        first = ds[np.arange(len(ds)),np.argmax(ds!=0,axis=1)]
        ds = ds[first>=0]
        if len(ds):
            chunks.append(ds)
            total += len(ds)
    else:
        front = np.concatenate(chunks)
        assert np.all((front @ w)%p == 0)
        assert np.any(np.all(front==0,axis=1)) and np.any(np.all(front==1,axis=1))
        print("cut",r,"gap",g,"parents",N,"survivors",len(front),
              "elapsed",round(monotonic()-start,1),flush=True)
        continue
    print("memory guard before",r,"parents",N,"gap",g,flush=True)
    break
print("verified frontier",front.shape,flush=True)
if len(front)<=20:
    for d in front:
        print("starts",int(d[0]),"changes",[(i,int(d[i])) for i in range(1,len(d)) if d[i]!=d[i-1]])
```
