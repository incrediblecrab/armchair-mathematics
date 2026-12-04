```python
from math import isqrt, comb
from bisect import bisect_left
from functools import lru_cache
from collections import Counter
import base64, zlib, shutil
import numpy as np

n, end = 8213, 4092
cases = ((0,1),(1,0),(1,-1))
b,h = [1],[0,-1]
for k in range(end):
    b.append(-b[-1]*(n-k)//(k+1))
for k in range(1,end):
    h.append(-h[-1]*(n-1-k)//k)
bp,hp = [0],[0]
for x,y in zip(b,h):
    bp.append(bp[-1]+x)
    hp.append(hp[-1]+y)
primes = [p for p in range(n//2+1,n+1)
          if all(p%d for d in range(2,isqrt(p)+1))]
R = [n-p for p in reversed(primes)]
assert R[-1]>=end

@lru_cache(maxsize=32)
def weights(p):
    r=min(n-p,end)
    return np.array([(b[k]%p,h[k]%p) for k in range(r+1)],dtype=np.int64)

def sums(ws):
    a=np.zeros((1,2),dtype=np.int64)
    for v in ws:
        a=np.concatenate((a-v,a,a+v))
    return a

@lru_cache(maxsize=24)
def righttable(p,r,d):
    a=sums(weights(p)[r+1-d:r+1])%p
    key=a[:,0]*p+a[:,1]
    ix=np.argsort(key,kind="stable")
    return np.r_[key[ix],p*p],ix

def digits(ids,d):
    return ((ids[:,None]//(3**np.arange(d,dtype=np.int64)))%3-1).astype(np.int8)

def join(t,c,S,p,r,cap=200000,maxstates=30000):
    w=weights(p)
    start=t+S.shape[1]
    g=r-start+1
    assert g>=0
    s=len(S)
    ell=min(range(g+1),key=lambda j:s*3**j+3**(g-j))
    d=g-ell
    if max(s*3**ell,3**d)>cap:
        return None
    target=-(S@w[t:start]+np.array([c*(bp[t]%p),c*(hp[t]%p)]))
    left=sums(w[start:start+ell])
    q=(target[:,None,:]-left[None,:,:]).reshape(-1,2)%p
    keys=q[:,0]*p+q[:,1]
    rk,ids=righttable(p,r,d)
    i=np.searchsorted(rk,keys)
    good=np.flatnonzero(rk[i]==keys)
    if not len(good):
        return np.empty((0,r-t+1),dtype=np.int8)
    i=i[good]
    mult=np.searchsorted(rk,keys[good],side="right")-i
    count=int(mult.sum())
    if count>maxstates:
        return None
    which=np.repeat(good,mult)
    ri=ids[np.repeat(i-np.cumsum(mult)+mult,mult)+np.arange(count)]
    out=np.concatenate((S[which//len(left)], digits(which%len(left),ell),digits(ri,d)),axis=1)
    if t<=2053 and start<=2054<=r:
        out=out[out[:,2053-t]==out[:,2054-t]]
    return out

def solve(t,c,y):
    j=bisect_left(R,t)
    S=np.array([[y]],dtype=np.int8)
    for depth,rawr in enumerate(R[j:],1):
        p=n-rawr
        r=min(rawr,end)
        nxt=join(t,c,S,p,r)
        if nxt is None:
            return ("defer",depth,p,len(S),r-t-S.shape[1]+1)
        if not len(nxt):
            return ("mod",depth,p)
        S=nxt
        if r==end:
            for a in S:
                if c*bp[t]+sum(x*int(v) for x,v in zip(b[t:],a))==0:
                    if c*hp[t]+sum(x*int(v) for x,v in zip(h[t:],a))==0:
                        print("EXACT NONZERO ASYMMETRY:",t,c,y,a.tolist(),flush=True)
                        return ("exact hit",depth,p)
            return ("exact exclusion",depth,p)
    raise AssertionError("large primes did not reach end")

# Audit the same join, including multiplicities, against direct enumeration.
from itertools import product
p=8179
test=np.array([[-1,0,1],[1,-1,0],[0,0,0]],dtype=np.int8)
for c in (0,1):
    r=n-p
    t=r-8
    brute=[s+v for s in map(tuple,test.tolist()) for v in product((-1,0,1),repeat=6)
           if (c*bp[t]+sum(x*z for x,z in zip(b[t:r+1],s+v)))%p==0
           and (c*hp[t]+sum(x*z for x,z in zip(h[t:r+1],s+v)))%p==0]
    assert sorted(map(tuple,join(t,c,test,p,r).tolist()))==sorted(brute)

hard=np.zeros((3,end+1),dtype=np.uint8)
for z,(c,y) in enumerate(cases):
    stats=Counter()
    deferred=Counter()
    for t in range(35,end+1):
        if t==2054:
            stats["2053 equality",0]+=1
            continue
        ans=solve(t,c,y)
        stats[ans[:2]]+=1
        if ans[0]=="defer":
            hard[z,t]=1
            deferred[ans[2]]+=1
        assert ans[0]!="exact hit", "retain the printed vector for Boolean completion"
    print((c,y),sorted(stats.items()),"top deferred primes:",deferred.most_common(12),flush=True)
assert hard.shape==(3,4093)
print("remaining counts",hard.sum(axis=1).tolist())
print("remaining masks, zlib(base85 output below encodes zlib-compressed little-bitorder packbits of flattened 3 x 4093):")
print(base64.b85encode(zlib.compress(np.packbits(hard.ravel(),bitorder="little").tobytes(),9)).decode())
print("native compiler available:",shutil.which("c++"))
```
