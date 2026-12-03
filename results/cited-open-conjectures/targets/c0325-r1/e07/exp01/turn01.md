```python
from math import comb
from functools import lru_cache
import os, tempfile, hashlib
import numpy as np

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def histograms(n, first, weight, total):
    h = [0] * n
    def rec(k, left):
        if k == first:
            w = weight(k)
            if left % w == 0:
                h[k-1] = left // w
                yield tuple(h)
            return
        w = weight(k)
        for j in range(left // w + 1):
            h[k-1] = j
            yield from rec(k-1, left-j*w)
    yield from rec(n, total)

def profiles(n, other):
    rows = []
    cache = {}
    for p in histograms(n, 1, lambda k:k, n):
        left = C(n,2) - sum(C(k,2)*p[k-1] for k in range(2,n+1))
        if left not in cache:
            cache[left] = [q for q in histograms(n, 2, lambda k:C(k,2), left)
                           if sum(q) >= other]
        rows.extend(p+q for q in cache[left])
    return np.array(rows, dtype=np.int32)

@lru_cache(None)
def draws(N, k, x):
    return tuple((i, C(k,i)*C(N-k,x-i))
                 for i in range(max(0,x+k-N), min(x,k)+1))

def score(i, mode):
    if i < 2:
        return 0
    if mode == 'M':
        return 3-i
    return 4 if i == 2 else 3 if i == 3 else -4*max(0,i-4)

@lru_cache(None)
def line(a,b,x,y,k,l,z,mode):
    return sum(u*v*score(i+j+z,mode)
               for i,u in draws(a,k,x) for j,v in draws(b,l,y))

def stats(A):
    n = A.shape[1]//2
    k = np.arange(1,n+1,dtype=np.int32)
    return (A[:,n:] @ k,
            ((A[:,:n]>0)*k).max(axis=1),
            ((A[:,n:]>0)*k).max(axis=1))

def contribution(A,n,m,x,y,z,mode):
    o = line(n,m,x,y,1,1,0,mode)
    w = ([line(n,m,x,y,k,0,z,mode) for k in range(1,n+1)] +
         [line(n,m,x,y,k,1,0,mode)-k*o for k in range(1,n+1)])
    return A @ np.array(w,dtype=np.int32)

def threshold(a,b,x,y,z,mode):
    D = C(a,x)*C(b,y)
    rhs = 3 if mode=='M' else 4*(x+y+z)
    return rhs*D-a*b*line(a,b,x,y,1,1,0,mode)

def run(a,b):
    A = profiles(a,b)
    B = A if a==b else profiles(b,a)
    u,pa,qa = stats(A)
    v,pb,qb = stats(B)
    ma = contribution(A,a,b,a,b,1,'M')
    mb = contribution(B,b,a,b,a,1,'M')
    target = threshold(a,b,a,b,1,'M')
    Is,Js = [],[]
    count0 = count1 = 0
    batch = max(1,min(128,500000//len(B)))
    for s in range(0,len(A),batch):
        end = min(s+batch,len(A))
        ok = u[s:end,None]+v[None,:] <= a*b
        count0 += int(ok.sum())
        # Keep the p-safe profiles for separate reporting.
        count1 += int((ok & ((pa[s:end,None]>=2)|(pb[None,:]>=2))).sum())
        ok &= ma[s:end,None]+mb[None,:] >= target
        i,j = np.nonzero(ok)
        if len(i):
            Is.append((i+s).astype(np.int32))
            Js.append(j.astype(np.int32))
    I = np.concatenate(Is) if Is else np.empty(0,np.int32)
    J = np.concatenate(Js) if Js else np.empty(0,np.int32)
    print("type", (1,a,b), "one-color profile counts",len(A),len(B),
          "ordinary>=0",count0,"also p unsafe",count1,
          "full Melchior (either p status)",len(I),flush=True)

    for mode in ('M','H'):
        samples = sorted(((x,y,z) for x in range(a+1) for y in range(b+1)
                          for z in range(2) if x+y+z >= (3 if mode=='M' else 5)),
                         key=lambda s:(sum(s),min(s[:2]),s[2]),reverse=True)
        for x,y,z in samples:
            if not len(I):
                break
            cap = x+y+z-(1 if mode=='M' else 3)
            # Each extant line has one of the recorded color compositions.
            # Ordinary mixed lines have at most 2 retained points, always <= cap.
            ea = ((np.minimum(pa,x)+z <= cap) &
                  (np.minimum(qa,x)+min(y,1) <= cap))
            eb = ((np.minimum(pb,y)+z <= cap) &
                  (np.minimum(qb,y)+min(x,1) <= cap))
            eligible = ea[I] & eb[J]
            if not eligible.any():
                continue
            ra = contribution(A,a,b,x,y,z,mode)
            rb = contribution(B,b,a,y,x,z,mode)
            keep = (~eligible) | (ra[I]+rb[J] >= threshold(a,b,x,y,z,mode))
            if not keep.all():
                I,J = I[keep],J[keep]
        badp = (pa[I]>=2)|(pb[J]>=2)
        print(mode,"ordered survivors",len(I),"including p unsafe",int(badp.sum()),
              "up to equal-color swap, p unsafe",
              int((badp & ((I<=J) if a==b else True)).sum()),flush=True)
    badp = (pa[I]>=2)|(pb[J]>=2)
    if a==b:
        badp &= I<=J
    I,J = I[badp],J[badp]
    fd,path = tempfile.mkstemp(prefix=f"nice19_{a}_{b}_",suffix=".npz",dir=".")
    os.close(fd)
    np.savez_compressed(path,R=A[I].astype(np.int8),B=B[J].astype(np.int8))
    print("saved",os.path.basename(path),"rows",len(I),
          "row format: p[1:n], off[1:n], both inclusive",flush=True)
    for i,j in zip(I[:2],J[:2]):
        print("example profile", A[i].tolist(),B[j].tolist(),flush=True)

for a,b in [(7,11),(8,10),(9,9)]:
    run(a,b)
```
