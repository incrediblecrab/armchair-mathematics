```python
# Glue two projective geometries along a common b-dimensional vector
# subspace, in generic relative position there (not identifying the points).
# Each partial flat has intersection dimensions i,k with i+k<b. When H
# is spanned, it is spanned on both sides, giving a saturated flat.
from functools import lru_cache as memo
from itertools import product
from math import comb,log
import numpy as np,sympy as sp,random,time
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return comb(n,k) if q==1 else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def solve(a,b,c,q,p,r):
    T=[(r,(b,a,b,c))]
    for j,l in product(range(a+1),range(c+1)):
        if j+b+l<r:T.append((j+b+l,(b,j,b,l)))
        for i in range(b):
            for k in range(b-i):
                if i+j+k+l<r:T.append((i+j+k+l,(i,j,k,l)))
    T.sort(reverse=True);H=[]
    for idx,(e,W) in enumerate(T):
        d=r-e
        if not d:H.append((1,));continue
        A=[(-1)**(d+1)*v for v in g(d-1)]
        i,j,k,l=W
        for vi,(f,(I,J,K,L)) in enumerate(T[1:idx],1):
            t=f-e
            if t<=0 or I<i or J<j or K<k or L<l:continue
            u=(-1)**(t+1)*Q(b-i,I-i,q)*Q(a-j,J-j,q)*q**((b-I)*(J-j))
            u*=Q(b-k,K-k,p)*Q(c-l,L-l,p)*p**((b-K)*(L-l))
            for x,s in enumerate(g(t)):
                for y,v in enumerate(H[vi]):A[x+y]+=u*s*v
        H.append(A)
    return H[-1]
rng=random.Random(631);best=(100,None);start=time.time();tot=0
for it in range(6000):
    a=rng.randint(0,6);b=rng.randint(1,8);c=rng.randint(0,6)
    if a+b+c<5:continue
    q,p=rng.choices([1,2,4,16,256,2**16],k=2);r=rng.randint(5,a+b+c)
    args=(a,b,c,q,p,r);G=solve(*args);tot+=1
    assert min(G)>0
    d=len(G)-1;s=(G[0]/G[-1])**(1/d)
    R=np.roots([b/G[0]*s**i for i,b in enumerate(G)][::-1])
    if max(abs(x.imag) for x in R)>1e-8:
        f=sp.Poly.from_list(G[::-1],sp.Symbol('t'))
        if sum(m for _,m in f.intervals())<d:
            print('FOUND',args,G,f.intervals());break
    R=sorted(abs(R));sep=min(log(y/x) for x,y in zip(R,R[1:]))
    if sep<best[0]:best=sep,args
    if time.time()-start>120:break
print(tot,best,round(time.time()-start,1))
```
