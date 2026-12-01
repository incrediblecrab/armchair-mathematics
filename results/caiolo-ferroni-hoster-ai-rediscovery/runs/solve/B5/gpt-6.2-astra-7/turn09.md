```python
from math import comb
from functools import lru_cache
import random,time
import numpy as np

def C(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n: return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Rows (rank, cardinality, numbers of contained flats of each type).
def geo(r,q,aff=False):
    if q==1: return [(i,i,[C(i,j) for j in range(i+1)]) for i in range(r+1)]
    return [(i,0 if not i else q**(i-1) if aff else (q**i-1)//(q-1),
             [1]+[(q**(i-j)*Q(i-1,j-1,q) if aff else Q(i,j,q)) for j in range(1,i+1)])
            for i in range(r+1)]
def trunc(A,r):
    if r==A[-1][0]: return A
    idx=[j for j,(d,n,row) in enumerate(A) if d<r]+[len(A)-1]
    return [(min(r,A[j][0]),A[j][1],[A[j][2][i] for i in idx if i<=j]) for j in idx]
def ds(A,B):
    return [(d+e,n+m,[v*sr[j] if j<len(sr) else 0 for v in row[:-1] for j in range(len(B))]+
             [v*row[-1] for v in sr]) for d,n,row in A for e,m,sr in B]
def elong(A,k):
    r=min(A[-1][1],A[-1][0]+k)
    if r==A[-1][1]: return geo(r,1)
    span=[]; out=geo(r-1,1); kept=[]
    for i,(d,n,row) in enumerate(A):
        sp=[C(n,a)-sum(v*span[j][a] for j,v in enumerate(row[:-1]) if v) for a in range(r)]
        span.append(sp)
        if n<=d+k: continue
        bs=[sum(v*(span[j][a] if a-A[j][0]<k else int(a==A[j][1] and a-A[j][0]==k))
                for j,v in enumerate(row) if v) for a in range(r)]
        out.append((d+k,n,bs+[row[j] for j in kept]+[1]))
        kept.append(i)
    return out
def pol(A):
    r=A[-1][0]; n=A[-1][1]
    B=1<<(r*(n.bit_length()+r.bit_length()+3))
    powr=[(-B)**d for d in range(r+1)]
    w=[(-1)**(d+1)*((B**(d+1)-1)//(B-1)) for d in range(r+1)]
    f=[1]
    for d,_,row in A[1:]:
        f.append(sum(f[j]*v*w[d-A[j][0]] for j,v in enumerate(row[:-1]) if v))
    val=sum(f[j]*v*powr[r-A[j][0]] for j,v in enumerate(A[-1][2]) if v)
    h=[]
    for i in range(r): val,b=divmod(val,B); h.append(b)
    assert h==h[::-1] and val==0
    g=[]
    for i in range((r-1)//2+1):
        a=h[i]; g.append(a)
        for t in range(r-2*i): h[i+t]-=a*C(r-1-2*i,t)
    return g
assert pol(elong(geo(3,2),1))==pol(trunc(geo(7,1),4))
assert pol(trunc(geo(4,1),3))==[3,5]
rng=random.Random(31009); start=time.monotonic(); best=(2,None); count=0
while time.monotonic()-start<85 and count<10000:
    r=rng.randint(3,10); q=rng.choice([2,4,7,31,257,2**16])
    aff=rng.randrange(2); A=geo(r,q,aff); ops=[(r,q,aff)]
    for _ in range(rng.randint(1,6)):
        r=A[-1][0]; op=rng.randrange(4)
        if op==0 and r>=4:
            t=rng.randint(max(3,r-5),r-1); A=trunc(A,t); ops.append(('T',t))
        if op==1 and r<16 and A[-1][1]>r:
            k=rng.randint(1,min(6,16-r)); A=elong(A,k); ops.append(('L',k))
        if op>=2 and len(A)<40 and r<16:
            d=rng.randint(1,min(6,16-r)); q=rng.choice([1,2,7,257,2**16]); A=ds(A,geo(d,q))
            ops.append(('sum',d,q))
            if op==3: A=trunc(A,r); ops.append(('T',r))
    if A[-1][0]<5: continue
    g=pol(A); count+=1
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    w=[a/g[0]*scale**i for i,a in enumerate(g)]
    z=np.sort(np.roots(w[::-1]))
    s=-1 if max(abs(z.imag))>1.e-6 else min(np.diff(z.real)/-z.real[:-1])
    if s<best[0]: best=s,(ops,g)
    if s<0: break
print("Truncation/elongation/sum samples",count,"closest",best)
```

