```python
from math import comb,log,exp
from functools import lru_cache
import random,time,numpy as np
@lru_cache(None)
def G(n,k,p):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,p)+p**k*G(n-1,k,p)
@lru_cache(None)
def W(i,j,I,J,q,p):
    if I>i or J>min(I,j):return 0
    return G(j,J,p)*sum((-1)**t*p**comb(t,2)*G(j-J,t,p)*G(i-J-t,I-J-t,q) for t in range(min(I,j)-J+1))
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
def get(m,n,p,q,r,af):
    L=sorted([(i,j,s) for i in range(m+1) for j in range(i+1) if W(m,m,i,j,q,p) for s in range(min(n,r-1-i)+1)],key=lambda z:z[0]+z[2])+[(m,m,n)]
    a=[i+s for i,j,s in L[:-1]]+[r]
    return calc(a,[[(t,c) for t,(I,J,S) in enumerate(L) if a[t]<d and I<=i and J<=j and S<=s and (c:=W(i,j,I,J,q,p)*(p**(s-S)*G(s-1,S-1,p) if af and S else G(s,S,p))*p**((j-J)*S))] for (i,j,s),d in zip(L,a)])
def metric(g):
    if len(g)<3:return 1
    d=len(g)-1;ls=(log(g[0])-log(g[-1]))/d
    arr=np.array([exp(log(v)+ls*i-log(g[0])) for i,v in enumerate(g)])
    R=np.roots(arr[::-1])
    if max(abs(x.imag/x) for x in R)>1e-6:return -max(abs(x.imag/x) for x in R)
    z=sorted(abs(x) for x in R)
    return min((v-u)/v for u,v in zip(z,z[1:]))
best=2;start=time.monotonic();random.seed(855)
for it in range(20000):
    m=random.randint(2,12);n=random.randint(1,12)
    if m+n<5:continue
    p=random.choice([2,4,7,16,64,256,65536]);q=p**random.choice([2,2,3,4,5,8,12])
    r=random.randint(5,min(m+n,17))
    args=m,n,p,q,r,random.randrange(2)
    g=get(*args);v=metric(g)
    if v<best:best=v;arg=args
    if v<0:
        print("candidate",args,g,flush=True)
        import sympy as sp
        x=sp.Symbol("x");pol=sp.Poly.from_list(g[::-1],x)
        if pol.count_roots(-sp.oo,0)<pol.degree():break
    if time.monotonic()-start>235:break
print("best",best,arg,it)
```
