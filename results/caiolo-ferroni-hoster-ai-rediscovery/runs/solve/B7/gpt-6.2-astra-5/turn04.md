```python
from functools import lru_cache
from collections import Counter
from math import comb, inf
import random,time,numpy as np,sympy as sp
C=lru_cache(None)
def B(r):return ('B',r)
def U(r,n):return B(r) if r<2 or r==n else ('U',r,n)
def P(r,q):return B(r) if r<2 else ('P',r,q)
def A(r,q):return B(r) if r<2 else ('A',r,q)
def T(r,m):
    if m[1]<=r:return m
    if r<2:return B(r)
    if m[0]=='B':return U(r,m[1])
    if m[0]=='U':return U(r,m[2])
    if m[0]=='T':return T(r,m[2])
    return ('T',r,m)
def S(*args):
    v=[n for m in args for n in (m[2] if m[0]=='S' else (m,))]
    b=sum(m[1] for m in v if m[0]=='B')
    v=[m for m in v if m[0]!='B']+([B(b)] if b else [])
    if not v:return B(0)
    if len(v)==1:return v[0]
    return ('S',sum(m[1] for m in v),tuple(sorted(v)))
@C
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@C
def lower(m,j):
    t,r,*p=m
    if j==0:return {B(0):1}
    if j==r:return {m:1}
    if t in ('B','U'):return {B(j):comb(p[0] if p else r,j)}
    if t=='P':return {P(j,p[0]):gb(r,j,p[0])}
    if t=='A':return {A(j,p[0]):p[0]**(r-j)*gb(r-1,j-1,p[0])}
    if t=='T':return lower(p[0],j)
    a,*rest=p[0]; b=S(*rest); c=Counter()
    for i in range(max(0,j-b[1]),min(j,a[1])+1):
        for f,v in lower(a,i).items():
            for g,w in lower(b,j-i).items():c[S(f,g)]+=v*w
    return c
@C
def FH(m):
    r=m[1]
    if not r:return (1,),(1,)
    f=[0]*(r+1);h=[0]*r
    for j in range(r):
        v=[0]*(j+1)
        for u,n in lower(m,j).items():
            for i,a in enumerate(FH(u)[0]):v[i]+=n*a
        s=(-1)**(r-j+1)
        for i,a in enumerate(v):
            for k in range(i,i+r-j):h[k]+=s*a;f[k]+=s*a
            f[i+r-j]+=s*a
    return tuple(f),tuple(h)
def gamma(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for j in range(d//2+1):g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    return g
def check(g):
    if len(g)==3:
        D=g[1]**2-4*g[0]*g[2]
        return D>=0,D/g[1]**2
    roots=np.roots([float(v/max(g)) for v in g[::-1]])
    if any(v.imag or v.real>=0 for v in roots):return exact(g),0
    z=sorted(float(-v.real) for v in roots);gap=1.
    for i,(a,b) in enumerate(zip(z,z[1:]),1):
        p,q=((a+b)/2).as_integer_ratio()
        v=g[-1];den=1
        for c in g[-2::-1]:
            den*=q;v=c*den-p*v
        if (-1)**i*v<=0:return exact(g),0
        gap=min(gap,((b-a)/(b+a))**2)
    return True,gap
def exact(g):
    x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in p.sqf_list()[1])
rng=random.Random(74193);best=(inf,None);count=0;start=time.monotonic()
def test(m):
    global best,count
    g=gamma(FH(m)[1]);ok,gap=check(g);count+=1
    if not ok:
        print("EXACT FAILURE",m,FH(m)[1],g,flush=True);raise SystemExit
    if gap<best[0]:best=(gap,(m,g))
def block(k):
    q=rng.choice((2,3,7,31,257))
    return rng.choice((P(k,q),A(k,q),B(k),U(k,k+rng.choice((1,10,199,9999)))))
for r in range(5,15):
    for q in (2,3,7,31,257):test(P(r,q));test(A(r,q))
for it in range(2500):
    r=rng.randrange(5,15);k=rng.randrange(2,r);m=block(k)
    while k<r:
        j=min(r,k+rng.randrange(1,6))
        if rng.randrange(2):m=T(j,S(m,B(j-k+rng.choice((0,1,7,199,9999)))))
        else:m=T(j,S(m,block(j-k+rng.randrange(0,4))))
        k=j
    if rng.randrange(3)==0:m=T(r,S(m,B(rng.choice((1,2,7,51)))))
    test(m)
    if it%100==99:lower.cache_clear();FH.cache_clear()
    if time.monotonic()-start>105:break
print("Exactly checked",count,"instances. Closest squared relative gamma root gap:",best)
```
