```python
from math import comb, log, exp
from functools import lru_cache as memo
import random,time,numpy as np
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def accum(r,a,terms):
    h=[0]*(r+a+1)
    for d,f,m in terms:
        if (r-d)%2==0:m=-m
        for i,v in enumerate(f):
            h[i]+=m*v;h[i+r-d+a]-=m*v
    for i in range(1,len(h)):h[i]+=h[i-1]
    return tuple(h[:-1])
@memo(None)
def pg(r,q):
    if not r:return (1,)
    return accum(r,1,((j,pg(j,q),G(r,j,q)) for j in range(r)))
def H(n,q,w,r):
    K=[]
    for j in range(r-1):
        Nj=sum((-1)**d*w[d+1]*G(n-d,j-d,q) for d in range(min(j+1,len(w)-1)))
        if Nj<G(n,j,q) or Nj>G(n,j,q)*min(w[1],q**(n-j)):return
        terms=[(i,pg(i,q),Nj*G(j,i,q)) for i in range(j+1)]
        terms.extend((l+1,K[l],G(n-l,j-l,q)) for l in range(j))
        K.append(accum(j+1,1,terms))
    return accum(r,0,[(i,pg(i,q),G(n,i,q)) for i in range(r)]+[(j+1,f,1) for j,f in enumerate(K)])
def gam(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
def test(g):
    if min(g)<=0:return True
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    l=[log(c)+s*i for i,c in enumerate(g)]
    rr=np.roots([exp(t-max(l)) for t in l[::-1]])
    return max(abs(rr.imag)/(1e-50+abs(rr)))>1e-6
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,t in enumerate(b):c[i+j]+=v*t
    return c
def go():
    random.seed(975);st=time.monotonic();cnt=0;best=(1e9,None)
    while time.monotonic()-st<150:
        n=random.randrange(4,17);r=random.choice([n+1,random.randint(5,n+1)])
        q=random.choice([2,4,8,16,256,2**16])
        w=[1];parts=[]
        for _ in range(random.randint(1,4)):
            a=random.randint(1,n+1);p=random.choice([2,q,2*q,q**2,4,16,256,random.randint(2,q+2)])
            kind=random.randint(0,2);parts.append((kind,a,p))
            if kind==0:b=[1]
            elif kind==1:
                b=[comb(max(a,p),k) for k in range(a)]+[comb(max(a,p)-1,a-1)]
            else:b=[G(a,j,p)*p**comb(j,2) for j in range(a+1)]
            if kind==0:
                for i in range(a):b=mul(b,[1,p**i])
            w=mul(w,b)
        if len(w)>n+2:
            w=w[:n+1];w.append((-1)**n*sum((-1)**i*v for i,v in enumerate(w)))
        h=H(n,q,w,r)
        if h is None:continue
        g=gam(h);cnt+=1
        if test(g):
            print("candidate (needs realization)",n,q,r,parts,w,h,g);return
        if len(g)==3:
            z=g[1]**2/(g[2]*g[0])
            if z<best[0]:best=z,(n,q,r,parts)
    print("checked",cnt,"best",best)
go()
```
