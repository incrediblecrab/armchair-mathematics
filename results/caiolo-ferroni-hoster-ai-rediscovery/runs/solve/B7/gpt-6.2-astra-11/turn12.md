```python
from math import comb, log, exp
from functools import lru_cache
import numpy as np
from random import Random
K=10
N=1<<(K-1)
def ranks(m):return [i+1 for i in range(K-1) if m>>i&1]
def mask(a):return sum(1<<(i-1) for i in set(a) if i)
Ix=[];Wt=[];Keep=[];Col=[]
for m in range(N):
    rr=ranks(m);ii=[];ww=[];kk=[]
    for b in range(len(rr)+1):
        ii.append(mask(rr[:b]+[j-1 for j in rr[b:]]))
        ww.append(rr[b-1] if b else 0)
        kk.append(b==len(rr) or rr[b]>1)
    Ix+=ii;Wt+=ww;Keep+=kk;Col+=[m]*len(ii)
Ix=np.array(Ix);Wt=np.array(Wt);Keep=np.array(Keep);Col=np.array(Col)
Starts=np.nonzero(np.diff(Col,prepend=-1))[0]
@lru_cache(None)
def liftweight(q,apex,ex):
    v=np.array([q**int(j) for j in Wt],dtype=object if ex else float)
    if not apex:v[~Keep]=0
    return v
def cap(a,r):
    a=a.copy()
    if r<K:
        n=1<<(r-1);a[n:2*n]=a[:n];a[2*n:]=0
    return a
@lru_cache(None)
def base(r,n,ex):
    def flag(m):
        ds=ranks(m);s=n;v=1
        for j in ds[::-1]:
            if j>r:return 0
            if j==r:continue
            v*=comb(s,j);s=j
        return v
    return np.array([flag(m) for m in range(N)],dtype=object if ex else float)
def go(spec,ex):
    r,n=spec[0];a=base(r,n,ex)
    for q,ap,k in spec[1:]:
        a=cap(np.add.reduceat(a[Ix]*liftweight(q,ap,ex),Starts),k)
    return a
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
L={k:lin(k) for k in range(5,K+1)}
def sep(g):
    if len(g)==3:return 1-4*(g[0]/g[1])*(g[2]/g[1])
    l=np.array([log(v) for v in g]);l+=np.arange(len(g))*(l[0]-l[-1])/(len(g)-1)
    z=sorted(np.roots(np.exp(l-max(l))[::-1]),key=abs)
    if any(abs(t.imag)>1e-6*abs(t) for t in z):return -1
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
rng=Random(1707);best=(1,);cnt=0
for it in range(14000):
    r=rng.randint(1,K);n=rng.choice([r,r+1,19,1009,100003])
    spec=[(r,n)]
    for j in range(rng.randint(3,14)):
        q=rng.choice([2,4,16,256,65536,3,7,23]);ap=rng.choice([0,1])
        k=rng.randint(max(2,r-2),r+1) if rng.random()<0.20 else r+1
        spec.append((q,ap,k));r=k
    if r<5:continue
    arr=go(spec,False)
    for k in range(5,min(K,r)+1):
        g=L[k]@arr[:1<<(k-1)];cnt+=1
        s=sep(g) if np.all(g>0) else -1
        if s<0 or s<best[0]:
            gg=L[k]@go(spec,True)[:1<<(k-1)]
            if min(gg)<=0:
                print("unexpected nonpositivity", spec,k,gg);raise SystemExit
            s=sep(gg)
            if s<0:
                import sympy as sp
                p=sp.Poly.from_list(list(gg[::-1]),sp.Symbol('t')).sqf_part()
                if p.count_roots(-sp.oo,0)!=p.degree():
                    print("CANDIDATE (field compatibility must be checked)",spec,k,gg.tolist(),flush=True);raise SystemExit
            if s<best[0]:best=(s,spec,k)
print(cnt,best)
```
