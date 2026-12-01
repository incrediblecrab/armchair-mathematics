```python
from functools import lru_cache as memo
from collections import Counter
from math import comb, log, exp
from random import Random
import numpy as np
import sympy as sp

# Cone with a partially filled vertex: put all lifts above every base
# point, but in the kernel of dimension c keep PG(l-1,q) for 0<=l<=c.
# Take cones only over a field containing a representation of the base.
@memo(None)
def gb(n,k,q):
    if k<0 or k>n:return 0
    return 1 if k==0 or k==n else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def U(r,n): return () if not r else ('u',r,n if r>1 else 1)
def rk(z): return z[1] if z else 0
def PG(r,q): return U(r,r) if r<2 else ('p',r,q)
def lift(z,c,l,q):
    if not z:return PG(l,q)
    if not c:return z
    if c==l and (z==U(1,1) or z[0]=='p' and z[2]==q):return PG(rk(z)+c,q)
    return ('q',c+rk(z),q,z,l)
def join(a,b):
    if not a or not b: return a or b
    if a[0]==b[0]=='u' and a[1]==a[2] and b[1]==b[2]: return U(rk(a)+rk(b),rk(a)+rk(b))
    return ('d',rk(a)+rk(b),*sorted((a,b)))
def cut(z,r):
    if rk(z)<=r:return z
    if r<2:return U(r,r)
    if z[0]=='u':return U(r,z[2])
    return ('t',r,z[2] if z[0]=='t' else z)
@memo(None)
def flats(z):
    if not z: return {():1}
    t,r=z[:2]; out=Counter()
    if t=='u':
        for i in range(r): out[U(i,i)]=comb(z[2],i)
    if t=='p':
        for i in range(r):out[PG(i,z[2])]=gb(r,i,z[2])
    if t=='q':
        q,base,l=z[2:]; c=r-rk(base)
        for j in range(l+1):out[PG(j,q)]+=gb(l,j,q)
        for f,n in flats(base).items():
            if not f:continue
            for j in range(l+1):
                for i in range(c-l+1):
                    h=i+j
                    out[lift(f,h,j,q)]+=n*gb(l,j,q)*gb(c-l,i,q)*q**((l-j)*i+(c-h)*rk(f))
    if t=='d':
        for a,i in flats(z[2]).items():
            for b,j in flats(z[3]).items(): out[join(a,b)]+=i*j
    if t=='t':
        for a,i in flats(z[2]).items():
            if rk(a)<r:out[a]=i
    out[z]=1
    return dict(out)
@memo(None)
def K(d,A):
    n=d-1+A
    return tuple((-1)**(d+1+j)*comb(n-j,j) for j in range(n//2+1))
@memo(None)
def gamma(z,A):
    r=rk(z)
    if not r:return (1,)
    out=[0]*((r-1+A)//2+1)
    for a,n in flats(z).items():
        if rk(a)>=r:continue
        u=gamma(a,1)
        for i,v in enumerate(K(r-rk(a),A)):
            for j,w in enumerate(u):out[i+j]+=n*v*w
    return tuple(out)
def quality(g):
    k=len(g)-1
    if k<2:return 99
    if k==2 and g[1]**2<4*g[0]*g[2]:return -1
    v=[log(c) for c in g]; m=max(v)
    # Newton polygon scaling for possibly extremely separated root clusters.
    slopes=[a-b for a,b in zip(v,v[1:])]
    split=[0]+[i for i in range(1,k) if slopes[i]-slopes[i-1]>32]+[k]
    gap=99
    for s,t in zip(split,split[1:]):
        if t==s+1:continue
        u=(v[s]-v[t])/(t-s)
        w=[v[i]+(i-s)*u for i in range(s,t+1)]
        zz=np.roots([exp(a-max(w)) for a in reversed(w)])
        if any(abs(a.imag)>2e-6*abs(a) for a in zz):return -1
        zz=sorted(abs(a) for a in zz)
        gap=min(gap,min(log(b/a) for a,b in zip(zz,zz[1:])))
    return gap
rng=Random(17095); best=(100,None); count=0
for it in range(2400):
    e=rng.choice([1,2,4,8]);q=2**e
    k=rng.randrange(1,7)
    z=rng.choice([U(k,k),U(k,k+1),U(k,max(k,min(q+1,60))),PG(k,q)])
    for step in range(rng.randrange(2,7)):
        k=rk(z)
        op=rng.randrange(7)
        if op==0 and k>=3:
            z=cut(z,rng.randrange(2,k))
            # Moore projection of a rank-k representation over GF(q).
            e*=k; q=2**e
        elif op==1:
            a=rng.randrange(1,4)
            z=join(z,rng.choice([PG(a,q),U(a,a),U(a,max(a,min(q+1,60)))]))
        else:
            if e<48 and rng.randrange(3)==0:e*=rng.choice([2,3]);q=2**e
            c=rng.randrange(1,5);z=lift(z,c,rng.randrange(c+1),q)
        if rk(z)>=14 or e>=192:break
    if not 5<=rk(z)<=16:continue
    g=gamma(z,0);count+=1;s=quality(g)
    if s<0:
        t=sp.Symbol("t"); f=sp.Poly.from_list(list(g[::-1]),t)
        if sum(m for _,m in f.intervals())<f.degree():
            print("EXACT FAILURE",z,g);break
    elif s<best[0]:best=s,z
    if it%10==0: gamma.cache_clear(); flats.cache_clear()
else: print("Representable partial cones:",count,"screened; tightest gap",best)
```
