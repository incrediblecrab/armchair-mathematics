```python
from functools import lru_cache
from math import comb
from itertools import combinations
import random, numpy as np
from sympy import Poly, symbols, oo
rng=random.Random(38491)
x=symbols('x')
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@lru_cache(None)
def pg(n,q):
    f=[1]*(1<<(n-1))
    for s in range(1,len(f)):
        j=s.bit_length()
        f[s]=ga(n,j,q)*pg(j,q)[s^(1<<(j-1))]
    return tuple(f)
@lru_cache(None)
def prodsteps(a,b,s):
    R=[i+1 for i in range(s.bit_length()) if s>>i&1]
    out={}
    def rec(t,i,j,A,B):
        if t==len(R):
            key=A,B
            out[key]=out.get(key,0)+1
            return
        r=R[t]
        for u in range(max(i,r-b),min(r-j,a)+1):
            v=r-u
            rec(t+1,u,v,A|(1<<(u-1) if 0<u<a else 0),B|(1<<(v-1) if 0<v<b else 0))
    rec(0,0,0,0,0)
    return tuple((i,j,n) for (i,j),n in out.items())
def join(A,a,B,b,r):
    return [sum(n*A[i]*B[j] for i,j,n in prodsteps(a,b,s)) for s in range(1<<(r-1))]
@lru_cache(None)
def weights(r):
    W=[[0]*(1<<(r-1)) for _ in range((r+1)//2)]
    for s in range(1<<(r-2)):
        if s&(s>>1):continue
        row=W[s.bit_count()];D=(1<<(r-1))-1-s
        T=D
        while True:
            row[T]+=(-1)**((T^D).bit_count())
            if not T:break
            T=(T-1)&D
    return tuple(tuple((s,n) for s,n in enumerate(v) if n) for v in W)
def gamma(f,r):
    return [sum(n*f[s] for s,n in w) for w in weights(r)]
def signval(h,z):
    from fractions import Fraction
    z=Fraction.from_float(float(z))
    p=z.numerator;q=z.denominator;y=h[-1];pw=q
    for v in reversed(h[:-1]):
        y=y*p+pw*v;pw*=q
    return (y>0)-(y<0)
def check(h):
    # For well-separated numerical roots, certify them using exact rational brackets.
    l=len(h)-1
    if l==2:
        disc=h[1]**2-4*h[0]*h[2]
        return disc>=0,float(disc/h[1]**2)
    a=np.roots([float(v/max(h)) for v in h[::-1]])
    if all(z.imag==0 and z.real<0 for z in a):
        a=sorted(-z.real for z in a)
        sep=min((v-u)/v for u,v in zip(a,a[1:]))
        if all(signval(h,-(u*v)**0.5)==(-1)**i for i,(u,v) in enumerate(zip(a,a[1:]),1)):
            return True,sep
    p=Poly.from_list(h[::-1],x).sqf_part()
    return p.count_roots(-oo,0)==p.degree(),1.
best=(1,None);N=0
for it in range(3600):
    leaves=[]
    for j in range(rng.randint(3,8)):
        d=rng.randint(1,8)
        q=rng.choice([1,1,2,4,16,256,2**16,2**32])
        r=rng.randint(1,d)
        leaves.append((pg(d,q)[:1<<(r-1)],r,('PG',d,q,r)))
    while len(leaves)>1:
        rng.shuffle(leaves)
        A,a,U=leaves.pop();B,b,V=leaves.pop()
        r=rng.randint(min(max(a,b),9),min(9,a+b))
        f=join(A,a,B,b,r); tree=(U,V,r)
        leaves.append((f,r,tree))
    if r<5:continue
    h=gamma(f,r);ok,w=check(h);N+=1
    if w<best[0]:best=w,tree
    if not ok:print('exact failure',tree,h,flush=True);break
else:print('exact successes',N,'closest',best)
```
