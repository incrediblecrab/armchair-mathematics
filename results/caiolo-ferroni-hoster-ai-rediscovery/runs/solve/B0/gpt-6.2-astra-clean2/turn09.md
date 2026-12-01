```python
from functools import lru_cache as C
from math import comb
import random,time,numpy as np,sympy as sp

@C(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if q==1:return comb(n,k)
    a=b=1
    for i in range(min(k,n-k)):
        a*=q**(n-i)-1
        b*=q**(i+1)-1
    return a//b

@C(None)
def core(k,s,q,u,j):
    # For each j-subspace in a q-space, find its intersection with the
    # subgeometry PG(s-1,u). Gaussian inversion on rational subspaces.
    a=[Q(s,e,u)*Q(k-e,j-e,q) for e in range(min(s,j)+1)]
    for e in reversed(range(len(a))):
        for i in range(e):a[i]-=Q(e,i,u)*a[e]
    assert sum(a)==Q(k,j,q) and min(a)>=0
    return a

@C(None)
def V(d,z):
    return [(-1)**(d-1+i)*comb(d-z-i,i) for i in range((d-z)//2+1)]
def calc(r,terms):
    if not r:return (1,),(1,)
    A=[[0]*(k//2+1) for k in range(r)]
    for k,c,p in terms:
        for j,h in enumerate(p):A[k][j]+=c*h
    out=[]
    for z in (1,0):
        g=[0]*((r-z)//2+1)
        for k,a in enumerate(A):
            for i,v in enumerate(V(r-k,z)):
                for j,u in enumerate(a):g[i+j]+=u*v
        out.append(tuple(g))
    return tuple(out)
@C(None)
def pg(r,q):
    return calc(r,((k,Q(r,k,q),pg(k,q)[1]) for k in range(r)))
@C(None)
def lift(k,s,q,u,r,n,t):
    # Lift a rank-r truncation of PG(n-1,t); include PG(s-1,u) in the core.
    if not r:return pg(s,u)
    def terms():
        for h in range(s+1):yield h,Q(s,h,u),pg(h,u)[1]
        for j in range(k+1):
            E=core(k,s,q,u,j)
            for i in range(1,r+1):
                if (i,j)==(r,k):continue
                c=(Q(n,i,t) if i<r else 1)*q**((k-j)*i)
                for e,v in enumerate(E):
                    if v:yield i+j,c*v,lift(j,e,q,u,i,i if i<r else n,t)[1]
    return calc(k+r,terms())
def check(g):
    if len(g)==3:return float((g[1]**2-4*g[0]*g[2])/g[1]**2)
    roots=np.roots([float(v/g[0]) for v in reversed(g)])
    if max(abs(z.imag)/max(abs(z),1e-100) for z in roots)>1e-5:
        f=sp.Poly.from_list(list(g[::-1]),sp.Symbol('x'))
        if sum(k for _,k in f.intervals())<f.degree():return -1
    roots=sorted(abs(i) for i in roots)
    return min((a-b)/(a+b) for a,b in zip(roots[1:],roots))
random.seed(1526);start=time.monotonic();i=0;worst=(1,None)
while i<40000 and time.monotonic()-start<180:
    R=random.randrange(5,13);k=random.randrange(1,R);s=random.randrange(k+1)
    r=R-k
    h=random.choice([2,4,8,16])
    q=2**h; u=random.choice([2**d for d in range(1,h+1) if h%d==0])
    t=random.choice([1,1,2,4,q])
    n=random.choice([r,r+1,2*r,30,10**5 if t==1 else 40])
    args=k,s,q,u,r,n,t
    g=lift(*args)[0];v=check(g)
    if v<worst[0]:worst=v,args
    if v<0:
        print("candidate",args,g);break
    i+=1
    if i%1500==0:lift.cache_clear()
print(i,worst)
```
