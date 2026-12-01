```python
# Three projective geometries with a diagonal kernel, generalizing the
# three rulings X x 0, 0 x X, and diag(X) in X x X.
from functools import lru_cache as memo
from itertools import product
from math import comb,log
import numpy as np,sympy as sp,time,random
@memo(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
@memo(None)
def triples(m,u,v,w,q):
    if u+v>m or u+w>m or v+w>m:return 0
    return Q(m,u,q)*Q(m-u,v,q)*q**(u*v)*sum(
        Q(u,i,q)*Q(v,j,q)*(-1)**(i+j)*q**(comb(i,2)+comb(j,2))*Q(m-i-j,w-i-j,q)
        for i in range(u+1) for j in range(v+1))
@memo(None)
def L(N,m,q):
    D={}
    for t in range(m+1):
        for U in product(range(m-t+1),repeat=3):
            c=Q(m,t,q)*triples(m-t,*U,q)
            if not c:continue
            for S in product(*(range(n-m+1) for n in N)):
                V=tuple(sorted(t+u+s for u,s in zip(U,S)))
                w=c
                for n,u,s in zip(N,U,S):w*=Q(n-m,s,q)*q**((m-t-u)*s)
                D[V,t]=D.get((V,t),0)+w
    return tuple((V,t,v) for (V,t),v in D.items())
@memo(None)
def FH(N,m,q,r,aug):
    if not r:return (1,)
    A=[0]*((r-(not aug))//2+1)
    for V,t,v in L(N,m,q):
        s=sum(V)-t;j=r-s
        if j<=0:continue
        for k,b in enumerate(g(j-(not aug))):
            for l,e in enumerate(FH(V,t,q,s,True)):A[k+l]+=(-1)**(j+1)*v*b*e
    return tuple(A)
start=time.time();best=(100,None);Ntest=0;rng=random.Random(741)
for it in range(500):
    m=rng.randint(1,6);N=tuple(sorted(m+rng.randint(0,3) for _ in range(3)))
    q=rng.choice([2,3,7,31,257])
    if sum(N)-m<5:continue
    for r in range(5,sum(N)-m+1):
        a=FH(N,m,q,r,False);Ntest+=1;assert min(a)>0
        d=len(a)-1;s=(a[0]/a[-1])**(1/d)
        R=np.roots([b/a[0]*s**i for i,b in enumerate(a)][::-1])
        if max(abs(x.imag) for x in R)>1e-8:
            f=sp.Poly.from_list(list(a[::-1]),sp.Symbol('t'))
            if sum(m for _,m in f.intervals())<d:
                print('FOUND',N,m,q,r,a,f.intervals());raise SystemExit
        R=sorted(abs(R));sep=min(log(y/x) for x,y in zip(R,R[1:]))
        if sep<best[0]:best=sep,(N,m,q,r)
    if time.time()-start>110:break
print(Ntest,best,round(time.time()-start,1))
```
