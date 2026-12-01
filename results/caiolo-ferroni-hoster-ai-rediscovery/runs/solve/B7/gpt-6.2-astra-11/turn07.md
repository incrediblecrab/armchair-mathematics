```python
from math import comb, prod
from itertools import product
from functools import lru_cache
import numpy as np
from random import Random
rng=Random(81)
K=9
N=1<<(K-1)
def mask(ds):
    s=m=0
    for d in ds:
        if d:s+=d;m|=1<<(s-1)
    return m
def jumps(m):
    rr=[i+1 for i in range(K-1) if m>>i&1]
    return [b-a for a,b in zip([0]+rr,rr)]
ix=[];iy=[];starts=[]
for m in range(N):
    starts.append(len(ix));ds=jumps(m)
    for a in product(*(range(d+1) for d in ds)):
        ix.append(mask(a));iy.append(mask([d-i for d,i in zip(ds,a)]))
ix=np.array(ix);iy=np.array(iy);starts=np.array(starts)
def mul(a,b):return np.add.reduceat(a[ix]*b[iy],starts)
def trunc(a,r):
    a=a.copy()
    if r<K:
        n=1<<(r-1);a[n:2*n]=a[:n];a[2*n:]=0
    return a
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def base(T,r,q,ex):
    def lo(j,k):
        if k==0 or k==j:return 1
        if T=='P':return ga(j,k,q)
        if T=='A':return q**(j-k)*ga(j-1,k-1,q)
        return comb(q if j==r else j,k)
    def f(m):
        ds=jumps(m);s=sum(ds)
        if s>r:return 0
        v=1;j=r
        for d in ds[::-1]:
            v*=lo(j,s);j=s;s-=d
        return v
    return np.array([f(m) for m in range(N)],dtype=object if ex else float)
def ev(spec,ex):
    T,r,*rest=spec
    if T!='J':return base(T,r,*rest,ex)
    a,b=rest
    return trunc(mul(ev(a,ex),ev(b,ex)),r)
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
def gen(depth):
    if not depth or rng.random()<0.27:
        r=rng.randint(2,10);T=rng.choice(['P','U','U','A'])
        q=rng.choice([2,3,7,23,127]) if T!='U' else rng.choice([r,r+1,2*r,100,100003,1000000007])
        return (T,r,q)
    a,b=gen(depth-1),gen(depth-1);d=min(K+1,a[1]+b[1])
    return ('J',rng.randint(min(2,d),d),a,b)
def sep(g):
    if len(g)==3:return 1-4*(g[0]/g[1])*(g[2]/g[1])
    l=np.log(np.array(g,dtype=float));l+=np.arange(len(g))*(l[0]-l[-1])/(len(g)-1)
    z=sorted(np.roots(np.exp(l-max(l))[::-1]),key=abs)
    if any(abs(t.imag)>1e-6*abs(t) for t in z):return -1
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
a=('J',9,('J',10,('J',8,('P',6,7),('P',7,7)),('J',5,('P',10,127),('P',4,2))),('J',8,('U',2,3),('J',10,('U',10,1000000007),('U',2,1000000007))))
g=L[5]@ev(a,True)[:16]
print("Rechecking the apparent hit: the uniform base-case must have exactly ONE full-rank flat. Corrected exact gamma:",g.tolist(),"discriminant sign:",np.sign(g[1]**2-4*g[0]*g[2]),flush=True)
best=(1,);nb=0
for it in range(14500):
    a,b=gen(2),gen(2);r=min(a[1]+b[1],K)
    if r<5:continue
    spec=('J',r,a,b);arr=ev(spec,False)
    for k in range(5,r+1):
        g=L[k]@arr[:1<<(k-1)];nb+=1
        s=sep(g) if np.all(g>0) else -1
        if s<0 or s<best[0]:
            gg=L[k]@ev(spec,True)[:1<<(k-1)]
            s=sep(gg)
            if s<0:
                import sympy as sp
                p=sp.Poly.from_list(list(gg[::-1]),sp.Symbol('t')).sqf_part()
                if p.count_roots(-sp.oo,0)!=p.degree():
                    print("NEW HIT",spec,k,gg.tolist(),flush=True);raise SystemExit
            if s<best[0]:best=(s,spec,k,gg.tolist())
print(nb,"consistent truncations; best:",best)
```
