```python
import numpy as np
from itertools import product
from math import comb
from time import monotonic

# Exhaust all simple binary rank-five matroids, as spanning subsets of PG(4,2).
# Split the 31 points into a fixed hyperplane (15 points) and its affine
# complement (16 points). GL(4,2) acts on the former; after choosing a
# representative there, the four independent translations still act on the latter.
def subset_map(images):
    a=np.zeros(1<<len(images),dtype=np.int32)
    for i,b in enumerate(images):
        a[1<<i:2<<i]=a[:1<<i] | (1<<b)
    return a
def orbit_reps(n,maps):
    seen=bytearray(1<<n); reps=[]
    for s in range(1<<n):
        if seen[s]:continue
        seen[s]=1;reps.append(s); todo=[s]
        while todo:
            u=todo.pop()
            for a in maps:
                v=int(a[u])
                if not seen[v]:seen[v]=1;todo.append(v)
    return reps
A=orbit_reps(15,[subset_map([((2*v)%16+v//8)-1 for v in range(1,16)]),
                 subset_map([(v^((v&1)<<1))-1 for v in range(1,16)])])
B=orbit_reps(16,[subset_map([v^b for v in range(16)]) for b in (1,2,4,8)])
print("Hyperplane subset reps:",len(A),"affine translation reps:",len(B),flush=True)

# Generate every linear subspace; masks encode nonzero vectors.
def extend(w,v):
    y=w|(1<<(v-1)); z=w
    while z:
        b=z&-z;z-=b
        y|=1<<((v^b.bit_length())-1)
    return y
ws=[[0]]
for i in range(5):
    ws.append(sorted({extend(w,v) for w in ws[-1] for v in range(1,32) if not w>>(v-1)&1}))
assert list(map(len,ws))==[1,31,155,155,31,1]
down={(j,i):np.array([[a for a,u in enumerate(ws[i]) if u&w==u] for w in ws[j]],dtype=np.int32)
      for j in range(1,6) for i in range(j)}
masks=[np.array(s,dtype=np.int64) for s in ws]
outside={j:masks[j][:,None]^masks[j-1][down[j,j-1]] for j in range(1,6)}

# For each rank mask D count flags by their last flat, then Mobius-transform
# the 16 flag-f entries to flag-h. Use the paper's Theorem 4.9 for gamma.
def test_batch(s):
    good={j:np.all((s[:,None,None]&outside[j])!=0,axis=2) for j in range(1,6)}
    alive=good[5][:,0];s=s[alive]; n=len(s)
    if not n:return 0,None,None
    F=np.ones((n,16),dtype=np.int64); ends={}
    for t in range(1,16):
        j=t.bit_length();u=t^(1<<(j-1));i=u.bit_length()
        v=good[j][alive].astype(np.int32)
        if i:v*=np.sum(ends[u][:,down[j,i]],axis=2,dtype=np.int32)
        ends[t]=v;F[:,t]=v.sum(axis=1)
    for b in (1,2,4,8):
        for t in range(16):
            if t&b:F[:,t]-=F[:,t-b]
    a=F[:,15];b=F[:,14]+F[:,13]+F[:,11];c=F[:,10]
    disc=b*b-4*a*c
    assert np.all(a>0) and np.all(b>0) and np.all(c>0)
    z=int(np.argmin(disc))
    v=(int(disc[z]),int(s[z]),int(a[z]),int(b[z]),int(c[z]))
    return n,v,(int(a.max()),int(b.max()),int(c.max()))
Bs=np.array(B,dtype=np.int64)<<15
N=0;best=None;peak=[0]*3
# It suffices to choose the fixed hyperplane among those meeting the
# restriction in the largest number of points. This test is invariant
# under both groups used in choosing the representatives.
pop=np.array([i.bit_count() for i in range(1<<16)],dtype=np.int8)
for a in A:
    s=a|Bs
    cnt=np.array([(a & w).bit_count()+pop[Bsq & (w>>15)] if False else
                  (a & w).bit_count()+pop[(Bs>>15)&(w>>15)] for w in ws[4]])
    s=s[np.max(cnt,axis=0)==a.bit_count()]
    for k in range(0,len(s),96):
        n,v,p=test_batch(s[k:k+96]);N+=n
        if n:
            if best is None or v<best:best=v
            peak=list(map(max,peak,p))
            if v[0]<0:
                print("COUNTEREXAMPLE mask, gamma and discriminant:",v,flush=True)
                raise SystemExit
print("Spanning representatives tested (duplicates possible):",N)
print("Least discriminant, point mask, gamma coefficients:",best,"maxima:",peak)
```
