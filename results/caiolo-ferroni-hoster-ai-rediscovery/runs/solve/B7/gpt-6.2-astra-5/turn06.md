```python
# Try free products: these couple the two ranks asymmetrically, unlike direct
# sums. rk(A+B)=min(rk_M(A)+|B|,rk(M)+rk_N(B)). A flat either contains
# all of M, or is F+B with F proper flat in M and null_N(B)<corank_M(F).
from functools import lru_cache
from collections import Counter
from math import comb
import random,time,numpy as np,sympy as sp
C=lru_cache(None)
def E(r):return ('e',r)
def U(r,n):return E(r) if r<2 or r==n else ('u',r,n)
def P(r,q):return E(r) if r<2 else ('p',r,q)
def A(r,q):return E(r) if r<2 else ('a',r,q)
def extend(m,k):
    if not k:return m
    if m[0]=='e':return E(m[1]+k)
    if m[0]=='b':return extend(m[2],m[3]+k)
    return ('b',m[1]+k,m,k)
def fp(m,n):
    if not m[1]:return n
    if not n[1]:return m
    if n[0]=='e':return extend(m,n[1])
    return ('f',m[1]+n[1],m,n)
@C
def gb(n,k,q):
    if not k or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@C
def size(m):
    t,r,*p=m
    if t=='e':return r
    if t=='u':return p[0]
    if t=='p':return (p[0]**r-1)//(p[0]-1)
    if t=='a':return p[0]**(r-1)
    if t=='b':return size(p[0])+p[1]
    return size(p[0])+size(p[1])
@C
def spanning(m,b):
    if b<m[1] or b>size(m):return 0
    return comb(size(m),b)-sum(n*spanning(u,b) for j in range(m[1]) for u,n in lo(m,j).items())
@C
def allowed(m,b,c):
    # Number of b-subsets having nullity < c.
    if b>size(m):return 0
    if b<c:return comb(size(m),b)
    return sum(a*spanning(u,b) for j in range(b-c+1,min(b,m[1])+1) for u,a in lo(m,j).items())
@C
def lo(m,j):
    t,r,*p=m
    if not j:return {E(0):1}
    if j==r:return {m:1}
    if t in ('e','u'):return {E(j):comb(size(m),j)}
    if t=='p':return {P(j,p[0]):gb(r,j,p[0])}
    if t=='a':return {A(j,p[0]):p[0]**(r-j)*gb(r-1,j-1,p[0])}
    a,b=p;v=Counter()
    if t=='b':
        for k in range(max(0,j-b),min(a[1],j)+1):
            for u,n in lo(a,k).items():v[extend(u,j-k)]+=n*comb(b,j-k)
        return v
    for k in range(min(a[1]-1,j)+1):
        nb=allowed(b,j-k,a[1]-k)
        if nb:
            for u,n in lo(a,k).items():v[extend(u,j-k)]+=n*nb
    if j>=a[1]:
        for u,n in lo(b,j-a[1]).items():v[fp(a,u)]+=n
    return v
@C
def FH(m):
    r=m[1]
    if not r:return (1,),(1,)
    f=[0]*(r+1);h=[0]*r
    for j in range(r):
        v=[0]*(j+1)
        for u,n in lo(m,j).items():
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
        p,q=((a+b)/2).as_integer_ratio();v=g[-1];den=1
        for c in g[-2::-1]:den*=q;v=c*den-p*v
        if (-1)**i*v<=0:return exact(g),0
        gap=min(gap,((b-a)/(b+a))**2)
    return True,gap
def exact(g):
    x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in p.sqf_list()[1])
rng=random.Random(73618);start=time.monotonic();best=(2,None);count=0
def block(k):
    q=rng.choice((2,3,7,31,257))
    return rng.choice((P(k,q),A(k,q),E(k),U(k,k+rng.choice((2,19,9999)))))
for it in range(5000):
    r=rng.randint(5,16);k=rng.randint(1,r-2);m=block(k)
    while k<r:
        j=min(r-k,rng.randint(2,7));n=block(j);k+=j
        m=fp(m,n) if rng.random()<.5 else fp(n,m)
    g=gamma(FH(m)[1]);ok,gap=check(g);count+=1
    if not ok:
        print("EXACT FAILURE",m,FH(m)[1],g,flush=True);break
    if gap<best[0]:best=(gap,(m,g))
    if it%100==99:
        for fun in (FH,lo,allowed,spanning):fun.cache_clear()
    if time.monotonic()-start>120:break
print("checked",count,"closest",best)
```
