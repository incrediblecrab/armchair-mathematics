```python
from math import comb, prod
from functools import cache
from itertools import product
import random, time, numpy as np, sympy as sp

# Map each block of source columns generically into a nested target
# subspace of dimension b[i]. Retain projective source points whose last
# nonzero block is selected. Orbits of source subspaces are pivot counts.
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def B(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def run(ns,bs,selected,q):
    def rank(w):
        s=z=m=0
        for t,b in zip(w,bs):
            s+=t;m=min(m,b-s)
        return s+m
    def flats(w):
        s=D=m=0
        for t,n,b in zip(w,ns,bs):
            s+=t;D+=n;m=min(m,b-s)
        s=D=0
        for t,n,b in zip(w,ns,bs):
            s+=t;D+=n
            if b-s==m and s!=D:return False
        return True
    @cache
    def info(w):
        r=rank(w)
        if not flats(w):return -1
        i=len(w)
        while i and not (w[i-1] and selected[i-1]):i-=1
        return r if rank(w[:i]+(0,)*(len(w)-i))==r else -1
    @cache
    def gamma(w,e):
        r=info(w)
        if not r:return (1,)
        a=[0]*((r-e)//2+1)
        for v in product(*(range(n+1) for n in w)):
            h=info(v)
            if h<0 or h==r:continue
            u=gamma(v,0);gap=power=0;m=(-1)**(r-h-1)
            for x,y in zip(w,v):
                power+=gap*y;gap+=x-y;m*=G(x,y,q)
            m*=q**power
            for i,c in enumerate(B(r-h-e)):
                t=m*c
                for j,b in enumerate(u):a[i+j]+=t*b
        return tuple(a)
    if info(ns)<5:return None
    return gamma(ns,1)
x=sp.Symbol("x")
def certified(p):
    d=len(p)-1
    if d==2:return p[1]**2>=4*p[0]*p[2] and min(p)>=0
    z=np.roots([c/p[0] for c in p[::-1]])
    if all(abs(t.imag)<1e-8 and t.real<0 for t in z):
        z=sorted(float(t.real) for t in z); ok=True
        for i in range(d-1):
            n,b=((z[i]+z[i+1])/2).as_integer_ratio();a=p[-1]; h=1
            for c in p[-2::-1]:
                h*=b;a=n*a+h*c
            if a*(-1)**(d-i-1)<=0:ok=False;break
        if ok:return True
    f=sp.Poly.from_list(list(p[::-1]),gens=x)
    return sum(m*g.count_roots(-sp.oo,0) for g,m in f.sqf_list()[1])==d
rng=random.Random(550281);start=time.monotonic();n=0
for it in range(50000):
    k=rng.choice([2,3,3,4,4,5])
    ns=tuple(rng.randint(1,7 if k<=3 else 4) for _ in range(k))
    bs=[];r=0
    for t in ns:
        r+=rng.randint(0 if r else 1,t)
        bs.append(r)
    if r<5:continue
    sel=tuple(rng.randrange(2) for _ in ns[:-1])+(1,)
    q=rng.choice((2,3,8,64,1024,65536))
    p=run(ns,tuple(bs),sel,q)
    if p is None:continue
    n+=1
    if not certified(p):
        print("FOUND",ns,bs,sel,q,p,flush=True)
        break
    if time.monotonic()-start>175:break
print("exact checks",n,"seconds",round(time.monotonic()-start,1))
```
