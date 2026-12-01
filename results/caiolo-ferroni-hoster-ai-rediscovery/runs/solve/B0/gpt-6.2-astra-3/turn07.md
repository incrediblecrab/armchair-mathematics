```python
from math import comb,log,exp
from functools import lru_cache as cache
import random,time,numpy as np
@cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@cache(None)
def gl(k,q):
    v=1
    for i in range(k):v*=q**k-q**i
    return v
@cache(None)
def sub(u,v,q):
    i,j,k=u; I,J,K=v
    if I>i or J>j or K>k+min(i-I,j-J):return 0
    return ga(i,I,q)*ga(j,J,q)*sum(ga(i-I,l,q)*ga(j-J,l,q)*gl(l,q)*ga(k,K-l,q)*q**((i+j-I-J-l)*(K-l)) for l in range(max(0,K-k),min(K,i-I,j-J)+1))
def calc(a,B):
    h=[]
    for i,b in enumerate(B):
        if i==0: h.append([1]);continue
        r=a[i]; D=[0]*(r+2)
        for j,c in b:
            d=r-a[j];c*=(-1)**(d+1)
            for k,t in enumerate(h[j]):
                v=c*t;D[k]+=v;D[k+d+1]-=v
        for k in range(1,r+1): D[k]+=D[k-1]
        h.append(D[:r+1])
    v=h[-1][:]
    for j,c in B[-1]:
        for k,t in enumerate(h[j]):v[k]+=(-1)**(a[-1]-a[j])*c*t
    d=len(v)-2;g=[]
    assert v[0]==0 and v[1:]==v[:0:-1]
    for j in range(d//2+1):g.append(v[j+1]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return g
def get(m,n,A,B,q,r,da,db):
    a=[];L=[]
    for i in range(m+1):
        for j in range(n+1):
            if (i,j)==(m,n):continue
            for k in range(min(m-i,n-j)+1):
                if not k and ((da and i and not j) or (db and j and not i)):continue
                ds=[i+j+k,A+j+k,B+i+k,A+B]
                d=min(ds)
                if d>=r or (d==ds[1] and i<m) or (d==ds[2] and j<n) or d==ds[3]:continue
                a.append(d);L.append((i,j,k))
    a.append(r);L.append((m,n,0))
    return calc(a,[[(t,c) for t,v in enumerate(L) if a[t]<d and (c:=sub(u,v,q))] for u,d in zip(L,a)])
def metric(g):
    if len(g)<3:return 1
    d=len(g)-1;ls=(log(g[0])-log(g[-1]))/d
    arr=np.array([exp(log(v)+ls*i-log(g[0])) for i,v in enumerate(g)])
    R=np.roots(arr[::-1])
    if max(abs(x.imag/x) for x in R)>1e-6:return -max(abs(x.imag/x) for x in R)
    z=sorted(abs(x) for x in R)
    return min((v-u)/v for u,v in zip(z,z[1:]))
random.seed(77);best=2;start=time.monotonic()
for it in range(20000):
    m=random.randint(2,10);n=random.randint(2,12)
    A=random.randint(1,m);B=random.randint(1,n)
    if A+B<5:continue
    q=random.choice([3,5,16,64,256,1024,65536]);r=random.randint(5,A+B)
    args=m,n,A,B,q,r,random.randrange(2),random.randrange(2)
    g=get(*args);v=metric(g)
    if v<best:best=v;arg=args
    if v<0:
        print("candidate",args,g,flush=True)
        import sympy as sp
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
        if p.count_roots(-sp.oo,0)<p.degree():break
    if time.monotonic()-start>235:break
print("best",best,arg,it)
```
