```python
from math import comb, log, prod
from functools import lru_cache as C
import numpy as np, sympy as sp

@C(None)
def ga(n,k,q):
    if not 0<=k<=n:return 0
    if not k or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Odd q, signs are quadratic characters of ordinary determinants.
def mi(q):return 1 if q%4==1 else -1
def split(n,s,q):return mi(q)**(n//2)*s
@C(None)
def O(n,s,q):
    if n==0:return 1 if s==1 else 0
    m=n//2
    if n%2:return 2*q**(m*m)*prod(q**(2*i)-1 for i in range(1,m+1))
    return 2*q**(m*(m-1))*(q**m-split(n,s,q))*prod(q**(2*i)-1 for i in range(1,m))
def iso(n,s,q):
    if n<=1:return 0
    return (q**(n-1)-1)//(q-1)+(split(n,s,q)*q**(n//2-1) if n%2==0 else 0)
@C(None)
def sub(n,s,q):
    rows=[];cnt=1
    for a in range(n//2+1):
        m=n-2*a;v=s*mi(q)**a
        if a:cnt=cnt*iso(m+2,v*mi(q),q)//ga(a,1,q)
        if not cnt:break
        for b in range(m+1):
            for t in (1,-1):
                den=O(b,t,q)*O(m-b,t*v,q)
                if den:rows.append((a,b,t,cnt*(O(m,v,q)//den)))
    assert all(sum(z for a,b,t,z in rows if a+b==j)==ga(n,j,q) for j in range(n+1))
    return tuple(rows)
def span(b,t,q):return b==0 or iso(b,t,q)>0
@C(None)
def FH(rad,n,s,q,r):
    if not r:return (1,), (1,)
    f=[0]*(r+2);h=f[:]
    for a,b,t,z in sub(n,s,q):
        if not span(b,t,q):continue
        for j in range(min(rad,r-a-b-1)+1):
            k=j+a+b;d=r-k;m=z*ga(rad,j,q)*q**((rad-j)*(a+b))*(-1)**(1+d)
            for i,v in enumerate(FH(j+a,b,t,q,k)[0]):
                w=v*m;f[i]+=w;f[i+d+1]-=w;h[i+d]-=w
    for i in range(r):f[i+1]+=f[i]
    return tuple(f[:r+1]),tuple(f[i]+h[i] for i in range(r))
def check(h,name):
    a=list(h); d=len(h)-1;g=[]
    for i in range(d//2+1):
        z=a[i];g.append(z)
        for j in range(d-2*i+1):a[j+i]-=z*comb(d-2*i,j)
    assert not any(a)
    if len(g)==3:v=(g[1]**2-4*g[0]*g[2])/g[1]**2
    else:
        logs=np.array([log(v) for v in g])
        logs-=np.arange(len(g))*((logs[-1]-logs[0])/(len(g)-1))
        rs=np.roots(np.exp(logs[::-1]-max(logs)))
        z=sorted(abs(i) for i in rs)
        v=-1 if any(i.imag for i in rs) else min(1-i/j for i,j in zip(z,z[1:]))
    if v<0:
        X=sp.Symbol('x')
        P=sp.Poly.from_list(g[::-1],X).sqf_part()
        if P.count_roots(-sp.oo,0)<P.degree():
            print("HIT quadric",name,g,h,flush=True);raise SystemExit
    return v
best=(1,None)
for r in (5,6,7,8,9,10,12,15,18,21):
    for q in (3,7,31,101,1009):
        for D in (r,r+1,r+3):
            for n in range(2,D+1):
                for s in (1,-1):
                    if not span(n,s,q):continue
                    name=(D-n,n,s,q,r);v=check(FH(*name)[1],name)
                    if v<best[0]:best=v,name
    print(r,best,flush=True)
```
