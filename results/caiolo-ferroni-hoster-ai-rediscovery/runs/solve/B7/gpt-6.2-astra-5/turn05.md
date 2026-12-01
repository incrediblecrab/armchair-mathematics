```python
# A different way to vary density: embed a represented matroid over F_q and
# cone it with full affine fibers. A flat through the vertex is the cone of
# a base flat F; the flats missing the vertex are the q^rk(F) linear sections
# over F. Can intersperse cones with restrictions, truncations and coloops.
from functools import lru_cache
from collections import Counter
from math import comb
import time,random,numpy as np,sympy as sp
C=lru_cache(None)
def E(r):return ('e',r)
def U(r,n):return E(r) if r<2 or r==n else ('u',r,n)
def cone(m,q):
    if not m[1]:return E(1)
    if m[1]==1:return U(2,q+1)
    return ('c',m[1]+1,m,q)
def col(m):return E(m[1]+1) if m[0]=='e' else ('b',m[1]+1,m)
def tr(m,r):
    if r<2:return E(r)
    if m[1]<=r:return m
    if m[0] in ('e','u'):return U(r,m[2] if m[0]=='u' else m[1])
    if m[0]=='t':return tr(m[2],r)
    return ('t',r,m)
@C
def lo(m,j):
    t,r,*p=m
    if not j:return {E(0):1}
    if j==r:return {m:1}
    if t in ('e','u'):return {E(j):comb(p[0] if p else r,j)}
    if t=='t':return lo(p[0],j)
    n=p[0]; q=p[1] if t=='c' else 1
    v=Counter({u:a*q**j for u,a in lo(n,j).items()})
    for u,a in lo(n,j-1).items():v[cone(u,q) if t=='c' else col(u)]+=a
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
rng=random.Random(59949);start=time.monotonic();best=(2,None);count=0
for it in range(5000):
    r=rng.randint(5,13);k=rng.randint(2,min(r-1,5));q=2**rng.choice([1,2,3,6])
    m=U(k,rng.randint(k,max(k,q+1)))
    while m[1]<r:
        z=rng.random()
        if z<.29:m=col(m)
        elif z<.4:
            n=m
            for _ in range(rng.choice((2,3,4))):n=col(n)
            m=tr(n,m[1]+1)
            # A representation after truncation may require extending fields.
            if q<65536:q=q*q
        else:
            if rng.randrange(5)==0 and q<65536:q=q*q
            m=cone(m,q)
    g=gamma(FH(m)[1]);ok,gap=check(g);count+=1
    if not ok:
        print("EXACT FAILURE",m,FH(m)[1],g,flush=True);break
    if gap<best[0]:best=(gap,(m,g))
    if it%10==9:lo.cache_clear();FH.cache_clear()
    if time.monotonic()-start>120:break
print("checked",count,"closest",best)
```
