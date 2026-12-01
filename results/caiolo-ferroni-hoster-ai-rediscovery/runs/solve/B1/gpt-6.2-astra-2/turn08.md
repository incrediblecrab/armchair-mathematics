```python
from functools import cache
from math import comb
import numpy as np
@cache
def g(n,k,q):
    if k<0 or k>n:return 0
    if k in (0,n):return 1
    return g(n-1,k-1,q)+q**k*g(n-1,k,q)
@cache
def cnt(d,v,k,u,q,m):
    N=m*((q**d-1)//(q-1))
    if d<k or v<u or v-u<d-k or v>N:return 0
    return comb(N-u,v-u)-sum(g(d-k,i-k,q)*cnt(i,v,k,u,q,m) for i in range(k,d))
def calc(A,p,B,q,m,r):
    L=[(a,b,u) for a in range(A) for b in range(B+1) for u in range(b,min(b+A-a,r-a)) if cnt(b,u,0,0,q,m)]
    L += [(A,b,-1) for b in range(B+1) if A+b<r]
    rk=lambda X:X[0]+(X[1] if X[2]==-1 else X[2])
    L.sort(key=rk);R=list(map(rk,L))+[r];L.append((A,B,-1))
    n=len(L)
    def z(i,j):
        a,b,u=L[i];c,d,v=L[j]
        if d<b or c<a:return 0
        if v==-1:return g(B-b,d-b,q)
        if u==-1:return 0
        return g(A-a,c-a,p)*g(B-b,d-b,q)*cnt(d,v,b,u,q,m)
    Z=[[z(i,j) if i<=j else 0 for j in range(n)] for i in range(n)]
    U=[[int(i==j) for j in range(n)] for i in range(n)]
    for j in range(1,n):
        for i in range(j-1,-1,-1):
            U[i][j]=-sum(U[k][j]*Z[i][k] for k in range(i+1,j+1) if Z[i][k])
    H=[(1,)]
    for j in range(1,n):
        h=[(-1)**R[j]*U[0][j]]*R[j]
        for i in range(1,j):
            c=(-1)**(R[j]-R[i])*U[i][j]*Z[0][i]
            if not c:continue
            for b in range(1,R[j]-R[i]):
                for a,v in enumerate(H[i]):h[a+b]+=c*v
        H.append(tuple(x//Z[0][j] for x in h))
    return H[-1]
def test(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    assert min(g)>0
    n=len(g)-1;s=(g[0]/g[-1])**(1/n)
    return max(abs(z.imag) for z in np.roots([c/g[0]*s**i for i,c in enumerate(g)][::-1]))>1e-5
import random
rng=random.Random(827)
for j in range(11000):
    A=rng.randint(1,8);B=rng.randint(1,8)
    if A+B<5:continue
    p,q,m=[rng.choice([2,3,7,23,101,1009]) for _ in range(3)]
    m=rng.choice([m,1])
    r=rng.randint(5,A+B)
    h=calc(A,p,B,q,m,r)
    if test(h):print('HIT',A,p,B,q,m,r,h,flush=True);break
    if j%500==0:print(j,flush=True)
```

