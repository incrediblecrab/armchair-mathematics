```python
# Free products: rk(S,T)=min(rk_A(S)+|T|,rk(A)+rk_B(T)).
# A proper flat omitting part of A has the form (S,T) with S a flat
# and null_B(T)<corank_A(S). Use projective geometries with parallel
# copies in B, or a uniform matroid B.
from functools import lru_cache as memo
from math import comb,log
import numpy as np, sympy as sp, random,time
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return comb(n,k) if q==1 else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def sweep(a,aq,b,bq,m,r):
    # q<0 denotes a uniform geometry of ground-set size -q; q=1 Boolean
    def size(j):
        if bq<0:return m*(j if j<b else -bq)
        return m*(j if bq==1 else (bq**j-1)//(bq-1))
    @memo(None)
    def f(j,k,q,n):
        if j>k:return 0
        if q>=1:return Q(n-j,k-j,q)
        return 1 if k==n else comb(-q-j,k-j)
    @memo(None)
    def inside(j,k,l):
        if bq<0:return f(j,l,bq,b) if k==b else comb(k-j,l-j)
        return Q(k-j,l-j,bq)
    @memo(None)
    def sub(j,t,k,w):
        if j>k or t>w:return 0
        if size(k)==w:return f(j,k,bq,b)
        # number of size-w supersets in a fixed k-space that span it
        def exact(l):
            return comb(size(l)-t,w-t)-sum(inside(j,l,v)*exact(v) for v in range(j,l))
        return f(j,k,bq,b)*exact(k)
    types=[(r,a,b,size(b))]
    for i in range(a+1):
        for j in range(b+1):
            if i==a:
                if a+j<r:types.append((a+j,i,j,size(j)))
            else:
                for t in range(j,min(size(j),j+a-i-1,r-i-1)+1):
                    types.append((i+t,i,j,t))
    types.sort(reverse=True)
    vals=[]
    for idx,(e,i,j,t) in enumerate(types):
        d=r-e
        if d==0:vals.append((1,));continue
        A=[(-1)**(d+1)*v for v in g(d-1)]
        for idx2,(e2,k,l,w) in enumerate(types[1:idx],1):
            wgt=e2-e
            if wgt<=0 or k<i or l<j or w<t:continue
            u=f(i,k,aq,a)*sub(j,t,l,w)*(-1)**(1+wgt)
            for x,v in enumerate(g(wgt)):
                for y,z in enumerate(vals[idx2]):A[x+y]+=u*v*z
        vals.append(A)
    return vals[-1]
rng=random.Random(822);best=(100,None);N=0;start=time.time()
for it in range(5000):
    a=rng.randrange(1,8);b=rng.randrange(1,8)
    if a+b<5:continue
    aq=rng.choice([1,2,7,31,257,-(a+rng.randint(1,1000))])
    bq=rng.choice([1,2,7,31,257,-(b+rng.randint(1,1000))])
    m=rng.choice([1,1,1,2,10,301]);r=rng.randint(5,a+b);args=(a,aq,b,bq,m,r)
    G=sweep(*args);assert min(G)>0,(args,G)
    d=len(G)-1;s=(G[0]/G[-1])**(1/d)
    roots=np.roots([b/G[0]*s**i for i,b in enumerate(G)][::-1]);N+=1
    if max(abs(x.imag) for x in roots)>1e-8:
        f=sp.Poly.from_list(G[::-1],sp.Symbol('t'))
        if sum(m for _,m in f.intervals())<d:
            print('FOUND',args,G,f.intervals());break
    R=sorted(abs(x) for x in roots);sep=min(log(y/x) for x,y in zip(R,R[1:]))
    if sep<best[0]:best=sep,args
    if time.time()-start>140:break
print(N,best,round(time.time()-start,1))
```
