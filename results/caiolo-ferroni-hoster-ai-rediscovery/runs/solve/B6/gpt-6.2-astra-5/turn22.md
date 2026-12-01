```python
from math import comb,prod,log,exp
from functools import lru_cache
import random,time,sympy as sp

@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

@lru_cache(None)
def orth(n,D,q):
    if n==0:return int(D==1)
    m=n//2
    if n%2:return 2*q**(m*m)*prod(q**(2*i)-1 for i in range(1,m+1))
    eta=(-1 if q%4==3 else 1)**m*D
    return 2*q**(m*(m-1))*(q**m-eta)*prod(q**(2*i)-1 for i in range(1,m))

@lru_cache(None)
def subs(s,n,D,q):
    L=-1 if q%4==3 else 1
    out={}; N=1
    for b in range(n//2+1):
        m=n-2*b; d=D*L**b
        for e in range(m+1):
            for f in [1,-1]:
                a1=orth(e,f,q)*orth(m-e,d*f,q)
                if not a1:continue
                V=N*orth(m,d,q)//a1
                for a in range(s+1):
                    T=(a+b,e,f);out[T]=out.get(T,0)+V*ga(s,a,q)*q**((s-a)*(b+e))
        if m<=1:break
        lines=(q**(m-1)-1)//(q-1)+(L**(m//2)*d*q**(m//2-1) if m%2==0 else 0)
        N=N*lines//((q**(b+1)-1)//(q-1))
        if not N:break
    return out

@lru_cache(None)
def weights(t):
    return [(-1)**j*comb(t-j,j) for j in range(t//2+1)]
@lru_cache(None)
def poly(s,n,D,q,r,mode,last):
    if s+n==0:return (1,)
    k=r if last else s+n;g=[0]*((k-last)//2+1)
    for (a,e,f),v in subs(s,n,D,q).items():
        h=a+e
        if h>=k:continue
        L=-1 if q%4==3 else 1
        if h and not (e==0 or e>=3 or (e==2 and f==L)) and mode==0:continue
        if mode==1 and h and (e==0 or (e==1 and f==-1)):continue
        t=k-h;P=poly(a,e,f,q,h,mode,False)
        for i,b in enumerate(weights(t-last)):
            w=b*v*(1 if t%2 else -1)
            for j,c in enumerate(P):g[i+j]+=w*c
    return tuple(g)
def check(g):
    if min(g)<=0:return -2
    a=[log(c) for c in g];z=[a[i]-a[i+1] for i in range(len(a)-1)]
    def f(t):
        b=[c+i*t for i,c in enumerate(a)];m=max(b)
        return sum((-1)**i*exp(x-m) for i,x in enumerate(b))
    m=min((-1)**(i+1)*f((x+y)/2) for i,(x,y) in enumerate(zip(z,z[1:])))
    if m>0:return m
    p=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
    return -1 if p.count_roots(-sp.oo,0)<p.degree() else 0
rng=random.Random(44);best=(2,None);start=time.time()
for it in range(6000):
    r=rng.choice([5,6,7,9,11,13,15]);n=rng.randrange(3,r+2);s=rng.randrange(max(0,r-n),min(r,r+3-n)+1)
    D=rng.choice([1,-1]);q=rng.choice([5,7,17,257,65537]);mode=rng.randrange(2)
    par=s,n,D,q,r,mode;g=poly(*par,True);v=check(g)
    if v<best[0]:best=v,par
    if v<0:print('target',best,g);break
    if time.time()-start>120:break
print(it,best)
```
