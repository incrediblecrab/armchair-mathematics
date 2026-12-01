```python
from math import comb
from functools import cache
import numpy as np, sympy as sp,time
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def path(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@cache
def pg(r,q,e):
    if r==0:return (1,)
    p=[0]*((r-e)//2+1)
    for j in range(r):
        m=(-1)**(r-j-1)*G(r,j,q)
        for i,b in enumerate(path(r-j-e)):
            for h,v in enumerate(pg(j,q,0)):p[i+h]+=m*b*v
    return tuple(p)
@cache
def span(h,k,m,q):
    return G(m*h,k,q)-sum(G(h,i,q**m)*span(i,k,m,q) for i in range(h))
@cache
def gam(D,m,q,l,r,e):
    if not r:return (1,)
    p=[0]*((r-e)//2+1)
    def add(h,w,g):
        t=r-h;w*=(-1)**(t-1)
        for i,b in enumerate(path(t-e)):
            a=w*b
            for j,v in enumerate(g):p[i+j]+=a*v
    for j in range(D+1):
        w=G(D,j,q**m)
        for k in range(j,min(r,m*j+1,j+l)):
            n=span(j,k,m,q)
            if n:add(k,w*n,pg(k,q,0))
        h=j+l
        if h<r and h<=m*j:add(h,w,gam(j,m,q,l,h,0))
    return tuple(p)
def check(p):
    z=np.roots([c/p[0] for c in p[::-1]])
    if min(p)>0 and all(abs(t.imag)<1e-8 and t.real<0 for t in z):
        z=sorted(float(t.real) for t in z)
        for i in range(len(z)-1):
            n,b=((z[i]+z[i+1])/2).as_integer_ratio(); a=p[-1]; h=1
            for c in p[-2::-1]:
                h*=b;a=n*a+h*c
            if a*(-1)**(len(z)-i-1)<=0:break
        else:return True
    f=sp.Poly.from_list(list(p[::-1]),gens=sp.Symbol("x"))
    return sum(m*g.count_roots(-sp.oo,0) for g,m in f.sqf_list()[1])==f.degree()
start=time.monotonic();n=0
for r in range(5,35):
    for D in range(2,r+2):
        for m in (2,3,5,8,16):
            if m*D<r:continue
            for q in (2,5,32,256):
                for l in sorted(set([max(0,r-D),max(0,r-D+1),max(0,r-D//2)])):
                    p=gam(D,m,q,l,r,1);n+=1
                    if not check(p):
                        print("FOUND",r,D,m,q,l,p,flush=True)
                        raise SystemExit
        if time.monotonic()-start>160:break
    print(r,n,round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>160:break
```
