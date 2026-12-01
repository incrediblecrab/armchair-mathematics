```python
# Impose rank caps on a flag of subspaces in a full projective geometry.
# For the span W of S, rank(S)=min_i(dim W - dim(W intersect V_i)+cap_i).
# A generic block triangular linear map realizes this rank function.
from functools import lru_cache as memo
from itertools import product,accumulate
from math import comb,log
import numpy as np,sympy as sp,random,time
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return comb(n,k) if q==1 else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def solve(N,C,q):
    n=sum(N);r=sum(C);k=len(N)
    types=[]
    for W in product(*(range(v+1) for v in N)):
        a=[0,*accumulate(w-c for w,c in zip(W,C))]
        m=max(a); i=max(i for i,v in enumerate(a) if v==m)
        if W[:i]!=N[:i]:continue
        types.append((sum(W)-m,W))
    types.sort(reverse=True);H=[]
    for idx,(e,W) in enumerate(types):
        d=r-e
        if d==0:H.append([1]);continue
        A=[(-1)**(d+1)*v for v in g(d-1)]
        for vi,(f,V) in enumerate(types[1:idx],1):
            j=f-e
            if j<=0 or any(v<w for w,v in zip(W,V)):continue
            u=(-1)**(j+1);exp=b=0
            for n,w,v in zip(N,W,V):
                exp+=b*(v-w); b+=n-v
                u*=Q(n-w,v-w,q)
            u*=q**exp
            for x,s in enumerate(g(j)):
                for y,t in enumerate(H[vi]):A[x+y]+=u*s*t
        H.append(A)
    return H[-1]
rng=random.Random(921);best=(100,None);start=time.time();tot=0
for it in range(5000):
    k=rng.randint(2,5);C=tuple(rng.randint(1,4) for _ in range(k))
    if sum(C)<5 or sum(C)>16:continue
    N=tuple(c+rng.choice([0,1,1,2,4,6]) for c in C)
    if np.prod([n+1 for n in N])>3000:continue
    q=rng.choice([1,2,5,17,101,1009]);a=solve(N,C,q);tot+=1
    assert min(a)>0
    d=len(a)-1;s=(a[0]/a[-1])**(1/d)
    R=np.roots([b/a[0]*s**i for i,b in enumerate(a)][::-1])
    if max(abs(x.imag) for x in R)>1e-8:
        f=sp.Poly.from_list(a[::-1],sp.Symbol('t'))
        if sum(m for _,m in f.intervals())<d:
            print('FOUND',N,C,q,a,f.intervals());break
    R=sorted(abs(R));sep=min(log(y/x) for x,y in zip(R,R[1:]))
    if sep<best[0]:best=sep,(N,C,q)
    if time.time()-start>95:break
print(tot,best,round(time.time()-start,1))
```
