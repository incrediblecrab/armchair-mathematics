```python
from functools import cache
from collections import deque
from math import comb
import numpy as np

def affine_reps():
    funcs=[lambda v:v^1, lambda v:((v<<1)&15)|(v>>3),
           lambda v:v^((v&1)<<1), lambda v: (v&12)|((v&1)<<1)|((v>>1)&1)]
    tables=[]
    for f in funcs:
        t=[0]*65536
        for m in range(1,65536):
            bit=m&-m
            t[m]=t[m^bit] | (1<<f(bit.bit_length()-1))
        tables.append(t)
    seen=bytearray(65536); reps=[]
    for m in range(65536):
        if seen[m]:continue
        queue=[m];seen[m]=1
        for b in queue:
            for t in tables:
                c=t[b]
                if not seen[c]:
                    seen[c]=1;queue.append(c)
        reps.append((m,len(queue)))
    return reps

@cache
def spaces(d):
    prev={1:(0,)};out=[]
    for j in range(d):
        out.extend((j,m,order) for m,order in prev.items())
        if j==d-1:break
        nex={}
        for m,V in prev.items():
            for v in range(1,1<<d):
                if (m>>v)&1:continue
                U=tuple(y^v for y in V)
                M=m|sum(1<<y for y in U)
                if M not in nex:nex[M]=V+U
        prev=nex
    return out

@cache
def table(d):
    # Each row is F^* for a spanning restriction, zero otherwise.
    if d==0:return np.ones((1,1),dtype=np.int64)
    X=np.arange(1<<((1<<d)-1),dtype=np.int64)
    f=np.zeros((len(X),d+1),dtype=np.int64)
    span=np.ones(len(X),dtype=bool)
    for j,M,V in spaces(d):
        s=d-j
        ix=sum(((X>>(y-1))&1)<<(k-1) for k,y in enumerate(V) if k) if j else np.zeros_like(X)
        a=table(j)[ix]*((-1)**(s+1))
        for t in range(s+1):f[:,t:t+j+1]+=a
        if s==1:span &= (X&(((1<<((1<<d)-1))-1)^(M>>1)))!=0
    f[~span]=0
    return f

def search():
    reps=affine_reps()
    B=np.arange(32768,dtype=np.int64)
    W=[]
    for j,M,V in spaces(5):
        ix=np.zeros_like(B);aff=[]
        for k,y in enumerate(V):
            if k==0:continue
            if y<16:ix|=((B>>(y-1))&1)<<(k-1)
            else:aff.append((y-16,k-1))
        # aggregate [5-j]_x * F, retaining 3 coeffs
        f=table(j)
        z=np.zeros((len(f),3),dtype=np.int64)
        for t in range(min(5-j,3)):
            l=min(j+1,3-t)
            z[:,t:t+l]+=(-1)**(6-j)*f[:,:l]
        W.append((j,M,aff,ix,z))
    best=None;weighted=0;cnt=0;minimum_gamma=None
    for A,mult in reps:
        h=np.zeros((len(B),3),dtype=np.int64)
        ok=np.ones(len(B),dtype=bool)
        for j,M,aff,ix,z in W:
            ai=sum(((A>>y)&1)<<k for y,k in aff)
            h+=z[ix|ai]
            if j==4 and not A&((M>>16)^65535):
                ok &= (B&(((M>>1)&32767)^32767))!=0
        a=h[:,0];b=h[:,1]-4*a;c=h[:,2]-6*a-2*b
        D=b*b-4*a*c
        cnt+=int(ok.sum());weighted+=mult*int(ok.sum())
        if ok.any():
            m=int(min(a[ok].min(),b[ok].min(),c[ok].min()))
            minimum_gamma=m if minimum_gamma is None else min(m,minimum_gamma)
            i=np.argmin(np.where(ok,D,2**62))
            cand=int(D[i]),A,int(i),tuple(map(int,(a[i],b[i],c[i])))
            if best is None or cand<best:best=cand
    print("orbit reps",len(reps),"tested",cnt,"weighted",weighted,"minimum",best,"min gamma",minimum_gamma)
search()
```
