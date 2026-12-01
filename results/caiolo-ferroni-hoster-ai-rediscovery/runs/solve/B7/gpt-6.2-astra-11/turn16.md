```python
from math import comb
from itertools import product
from random import Random
import numpy as np
rng=Random(519);ng=np.random.default_rng(515)
K=6;N=1<<(K-1);B=48
def mask(ds):
    s=m=0
    for d in ds:
        if d:s+=d;m|=1<<(s-1)
    return m
X=[];Y=[];start=[];ci=[];cw=[];keep=[];cs=[]
for m in range(N):
    rr=[i+1 for i in range(K-1) if m>>i&1]
    ds=[b-a for a,b in zip([0]+rr,rr)]
    start.append(len(X))
    for u in product(*(range(d+1) for d in ds)):
        X.append(mask(u));Y.append(mask([b-a for a,b in zip(u,ds)]))
    cs.append(len(ci))
    for b in range(len(rr)+1):
        ci.append(sum(1<<(j-1) for j in set(rr[:b]+[j-1 for j in rr[b:]]) if j))
        cw.append(rr[b-1] if b else 0);keep.append(b==len(rr) or rr[b]>1)
X,Y,ci,cw,keep=map(np.array,(X,Y,ci,cw,keep))
def cap(a,r):
    if r<K:
        n=1<<(r-1);a[:,n:2*n]=a[:,:n];a[:,2*n:]=0
    return a
def make(depth,ex=None,sp=None):
    if sp is None:t=rng.choices(['U','J','C'],[1 if depth else 1,1.3 if depth else 0,3.8 if depth else 0])[0]
    else:t=sp[0]
    if t=='U':
        r=rng.randint(1,5) if sp is None else sp[1]
        ns=ng.choice([r,r+1,19,127,65537],B) if sp is None else [sp[2]]
        row=[]
        for n in ns:
            z=[]
            for m in range(N):
                v=1;s=int(n)
                for j in range(K-1,0,-1):
                    if m>>(j-1)&1:
                        if j>r:v=0;break
                        if j<r:v*=comb(s,j);s=j
                z.append(v)
            row.append(z)
        return r,np.array(row,dtype=np.longdouble if ex is None else object),[(t,r,int(n)) for n in ns]
    a,A,f=make(depth-1,ex,None if sp is None else sp[-1]); qs=None
    if t=='J':
        b,Yy,g=make(depth-1,ex,None if sp is None else sp[-2])
        Z=np.add.reduceat(A[:,X]*Yy[:,Y],start,axis=1)
        r=a+b
    else:
        ap=rng.choice([0,1]) if sp is None else sp[2]
        qs=ng.integers(1,22,size=B) if sp is None else [sp[3]]
        if ex is None:w=np.exp2(np.array(qs,dtype=np.longdouble)[:,None]*cw)
        else:w=np.array([[1<<(int(q)*int(c)) for c in cw] for q in qs],dtype=object)
        if not ap:w[:,~keep]=0
        Z=np.add.reduceat(A[:,ci]*w,cs,axis=1);r=a+1
    k=rng.randrange(2,r+1) if rng.random()<.30 and sp is None else r
    if sp is not None:k=sp[1]
    return k,cap(Z,k),([(t,k,v,u) for v,u in zip(g,f)] if t=='J' else [(t,k,ap,int(q),u) for q,u in zip(qs,f)])
def lin(r):
    n=1<<(r-1);L=np.zeros((3,n),dtype=int)
    for m in range(n//2):
        if m&(m<<1):continue
        d=n-1-m;s=d;i=m.bit_count()
        while True:
            L[i,s]+=(-1)**((d^s).bit_count())
            if s==0:break
            s=(s-1)&d
    return L
L={k:lin(k) for k in (5,6)}
best=(1,);cnt=0
for i in range(6600):
    r,A,spec=make(rng.randint(4,7))
    for k in range(5,min(K,r)+1):
        G=A[:,:1<<(k-1)]@L[k].T
        qual=1-4*(G[:,0]/G[:,1])*(G[:,2]/G[:,1]);cnt+=len(G)
        b=np.argmin(qual)
        if qual[b]<best[0] or qual[b]<0:
            s=spec[b]; rr,ar,_=make(0,True,s)
            a,c,d=(L[k]@ar[0,:1<<(k-1)]).tolist()
            v=(c*c-4*a*d)/(c*c)
            if v<0:
                print("CANDIDATE",s,k,[a,c,d],flush=True);raise SystemExit
            if v<best[0]:best=(v,s,k)
print(cnt,best)
```
