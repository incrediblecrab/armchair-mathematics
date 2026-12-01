```python
from functools import cache
from math import comb, prod, log, gcd
import numpy as np, sympy as sp, random, time

# Flats of matroids on isotropic or nonisotropic points of a Hermitian space.
# A section is described by (radical dimension, nondegenerate dimension).
@cache
def G(n,k,Q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,Q)+Q**k*G(n-1,k,Q)
@cache
def U(n,q):return q**comb(n,2)*prod(q**i-(-1)**i for i in range(1,n+1))
@cache
def isot(n,t,q):
    if not t:return 1
    # Ordered isotropic line flag, divided by number of such flags per t-space
    return isot(n-2,t-1,q)*(q**n-(-1)**n)*(q**(n-1)-(-1)**(n-1))//(q**(2*t)-1)
@cache
def down(s,n,q,mode):
    Q=q*q;l=[]
    for t in range(n//2+1):
        for v in range(n-2*t+1):
            m=isot(n,t,q)*U(n-2*t,q)//(U(v,q)*U(n-2*t-v,q))
            for i in range(s+1):
                u=i+t
                if u+v>0 and (v==1 if mode==0 else v==0):continue
                l.append((u,v,m*G(s,i,Q)*Q**((s-i)*(t+v))))
    return l
@cache
def F(s,n,q,mode):
    r=s+n
    if not r:return (1,)
    p=[0]*(r+1)
    for u,v,m in down(s,n,q,mode):
        d=r-u-v
        if not d:continue
        w=(-1)**(d+1)*m
        for i,b in enumerate(F(u,v,q,mode)):
            for j in range(i,i+d+1):p[j]+=w*b
    return tuple(p)
def calc(s,n,q,mode,r):
    p=[0]*r
    for u,v,m in down(s,n,q,mode):
        d=r-u-v
        if d<=0:continue
        for i,b in enumerate(F(u,v,q,mode)):
            a=b*m*(-1)**(d+1)
            for j in range(i,i+d):p[j]+=a
    assert p==p[::-1]
    g=[]
    for i in range((r+1)//2):
        a=p[i];g.append(a)
        for j in range(r-2*i):p[i+j]-=a*comb(r-1-2*i,j)
    return g
x=sp.Symbol("x")
def chk(g):
    ls=np.array(list(map(log,g)));d=len(g)-1
    z=np.roots(np.exp(ls-ls[0]+np.arange(d+1)*(ls[0]-ls[-1])/d)[::-1])
    if max(abs(u.imag/u) for u in z)>1e-5:
        B=sp.Poly.from_list([a//gcd(*g) for a in g[::-1]],x).sqf_part()
        if B.count_roots(-sp.oo,0)<B.degree():return -1
    zz=sorted(map(abs,z));return min(b/a-1 for a,b in zip(zz,zz[1:]))
best={};ct=0;start=time.monotonic()
for n in range(2,23):
    for s in range(min(7,23-n)):
        for q in (2,3,7,31,127):
            for mode in (0,1):
                for r in range(max(5,s+n-5),s+n+1):
                    g=calc(s,n,q,mode,r);ct+=1
                    m=chk(g)
                    if m<0: print('FOUND',s,n,q,mode,r,g,flush=True);raise SystemExit
                    if m<best.get(r,(999,))[0]:best[r]=(m,(s,n,q,mode))
    if time.monotonic()-start>210:break
print(ct,[(r,round(v[0],6),v[1]) for r,v in best.items()])
```

