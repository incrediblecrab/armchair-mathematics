```python
from math import comb
from functools import lru_cache
import numpy as np
from random import Random
K=6;N=1<<(K-1)
def ranks(m):return [i+1 for i in range(K-1) if m>>i&1]
def mask(a):return sum(1<<(i-1) for i in set(a) if i)
Ix=[];Wt=[];Keep=[];Starts=[]
for m in range(N):
    rr=ranks(m);Starts.append(len(Ix))
    for b in range(len(rr)+1):
        Ix.append(mask(rr[:b]+[j-1 for j in rr[b:]]))
        Wt.append(rr[b-1] if b else 0)
        Keep.append(b==len(rr) or rr[b]>1)
Ix=np.array(Ix);Wt=np.array(Wt);Keep=np.array(Keep)
def runstep(arr,q,ap,k):
    wt=np.asarray(q,dtype=np.longdouble)[:,None]**Wt
    if not ap:wt[:,~Keep]=0
    a=np.add.reduceat(arr[:,Ix]*wt,Starts,axis=1)
    if k<K:
        n=1<<(k-1);a[:,n:2*n]=a[:,:n];a[:,2*n:]=0
    return a
@lru_cache(None)
def base(r,n):
    def flag(m):
        ds=ranks(m);s=n;v=1
        for j in ds[::-1]:
            if j>r:return 0
            if j==r:continue
            v*=comb(s,j);s=j
        return v
    return np.array([flag(m) for m in range(N)],dtype=np.longdouble)
def lin(r):
    n=1<<(r-1);L=np.zeros(((r-1)//2+1,n),dtype=int)
    for m in range(n//2):
        if m&(m<<1):continue
        d=n-1-m;s=d;i=m.bit_count()
        while True:
            L[i,s]+=(-1)**((d^s).bit_count())
            if s==0:break
            s=(s-1)&d
    return L
L={k:lin(k) for k in (5,6)}
rng=np.random.default_rng(591);rr=Random(519)
for mode in ['free','increasing','constant']:
    best=(1,);cnt=0;bad=0;closest=None
    for it in range(500):
        r=rr.randrange(1,5);n=rr.choice([r,r+1,19,1009]);spec0=(r,n)
        B=150
        arr=np.broadcast_to(base(r,n),(B,N));hist=[];exps=rng.integers(1,7,size=B)
        for j in range(rr.randrange(4,11)):
            if mode=='increasing':
                exps=exps*rng.choice([1,1,1,2],size=B); exps=np.minimum(exps,128)
            elif mode=='constant':pass
            else:exps=rng.integers(1,25,size=B)
            q=np.exp2(exps.astype(np.longdouble))
            ap=rr.randrange(2);k=rr.randrange(max(2,r-2),r+2) if rr.random()<0.3 else r+1
            r=k; hist.append((exps.copy(),ap,k));arr=runstep(arr,q,ap,k)
            for k in (5,6):
                if k>r:continue
                g=arr[:,:1<<(k-1)]@L[k].T
                qual=1-4*(g[:,0]/g[:,1])*(g[:,2]/g[:,1])
                t=np.argmin(qual);s=qual[t];cnt+=B
                if s<best[0]:
                    best=(float(s),spec0,[(int(e[t]),ap,v) for e,ap,v in hist],k)
                if s<-1e-10:bad+=1
    print(mode,cnt,best,"negative batches",bad,flush=True)
```
