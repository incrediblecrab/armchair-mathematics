```python
from pathlib import Path
from tempfile import mkdtemp
import sys
import numpy as np

work = Path(mkdtemp(prefix="iu12-", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r'''
from math import comb
from functools import cache
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def S(n,k):
    return sum(comb(n,j) for j in range(k+1))

@cache
def K(t,i):
    return S(t+2*i,i)

def I(n,t):
    if not t: return 1 << n
    i,odd=divmod(n-t,2)
    return K(t,i) << odd

def P(h,p,q):
    if min(p,q)==0: return I(h+p+q,max(p,q))
    return max(K(p,i)*K(q,h//2-i) for i in range(h//2+1)) << (h%2)

@cache
def types(h):
    return [(a,j-a) for j in range(h//2) for a in range(j+1)]

@cache
def N(h,j):
    return sum(C(h,min(k-2*j,h-k)) for k in range(h+1))

@cache
def box(h,a,b):
    if a+b==0: return 1 << h
    return min(N(h,a+b), upper(h-2*(a+b),2*a,2*b))

@cache
def upper(h,p,q):
    if p>q: return upper(h,q,p)
    n=h+p+q
    prod=P(h,p,q)
    if p<=1 or h==0: return prod
    # A boundary pin implies product containment. Otherwise apply the
    # lower-slack bound separately to each fixed exterior configuration.
    interior=sum(C(p,a)*C(q,b)*box(h,a,b) for a,b in types(h))
    u=max(interior,prod)
    if n<=60:
        u=min(u,I(n,p)*I(n,q)//(1<<n))
    assert u>=prod
    return u

def graphs(h,work):
    # Bit 0 is the first coordinate in each prefix.
    words=np.arange(1<<h,dtype=np.int32)
    cnt=np.array([i.bit_count() for i in range(1<<h)],np.int8)
    peak=np.zeros((1<<h,1<<h),np.int8)
    for k in range(1,h+1):
        v=cnt[words&((1<<k)-1)]
        np.maximum(peak,v[:,None]+v[None,:]-k,out=peak)
    diag=peak.diagonal()
    ts=types(h)
    pieces=[words[diag>=np.maximum(2*a,2*cnt+2*b-h)] for a,b in ts]
    assert all(len(us)==N(h,a+b) for us,(a,b) in zip(pieces,ts))
    u=np.concatenate(pieces)
    typ=np.repeat(np.arange(len(ts)),list(map(len,pieces)))
    aa,bb=np.array(ts,np.int8)[typ].T
    wt=cnt[u]
    lut={}
    reps=[]
    inv=[]
    for i,ui in enumerate(u):
        bad=peak[ui,u]<np.maximum(aa[i]+aa,wt[i]+wt+bb[i]+bb-h)
        assert not bad[i]
        key=np.packbits(bad,bitorder="little").tobytes()
        if key not in lut:
            lut[key]=len(reps)
            reps.append(i)
        inv.append(lut[key])
    r=np.array(reps)
    mat=np.stack([np.packbits(np.unpackbits(np.frombuffer(k,np.uint8),bitorder="little")[r],bitorder="little") for k in lut])
    mult=np.zeros((len(r),len(ts)),np.int32)
    np.add.at(mult,(inv,typ),1)
    edges=sum(int(i).bit_count() for i in mat.ravel())//2
    np.savez(work/f"g{h}.npz",adj=mat,mult=mult,words=u,typ=typ,inv=inv)
    print("Graph H, profiles, classes, conflict edges:",h,len(u),len(r),edges,flush=True)
'''
(work/"iu.py").write_text(src)
sys.path.insert(0,str(work))
from iu import *

for h in (8,10,12):
    print("H, raw counts, section boxes:",h,[N(h,j) for j in range(h//2)],
          [box(h,a,b) for a,b in types(h)],flush=True)
    graphs(h,work)

h=12
ts=types(h)
W=[sum(N(h,j)*C(t,j) for j in range(6)) for t in range(5999)]
raw=[]
remaining=[]
for q in range(1,3000):
    for p in range(1,q+1):
        prod=P(12,p,q)
        if W[p+q]<=prod: continue
        raw.append((p,q))
        if p==1: continue
        if sum(C(p,a)*C(q,b)*box(12,a,b) for a,b in ts)>prod:
            remaining.append((p,q))
np.savez(work/"filter.npz",raw=np.array(raw),remaining=np.array(remaining))
print("Unordered pairs checked:",2999*3000//2)
print("Raw weight survivors:",len(raw),"largest q:",max(q for p,q in raw))
print("After (1.1) and certified fixed-exterior section boxes:",
      len(remaining),"largest q:",max(q for p,q in remaining))
print("First surviving pairs:",remaining[:25])
```
