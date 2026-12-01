```python
from math import comb
from functools import cache
import numpy as np, sympy as sp, time
start=time.monotonic()
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def B(d):return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def npg(r,q):return (q**r-1)//(q-1)
@cache
def sub(j,k,q):
    if k<j or k>npg(j,q):return 0
    return comb(npg(j,q),k)-sum(G(j,i,q)*sub(i,k,q) for i in range(j))
@cache
def bl(r,e):
    if not r:return (1,)
    p=[0]*((r-e)//2+1)
    for j in range(r):
        for i,b in enumerate(B(r-j-e)):
            m=(-1)**(r-j-1)*comb(r,j)*b
            for t,v in enumerate(bl(j,0)):p[i+t]+=m*v
    return tuple(p)
@cache
def el(r,q,l,s,e):
    # rank-s truncation of elongation by l, clamped to full ground rank
    if not s:return (1,)
    p=[0]*((s-e)//2+1)
    def add(d,m,g):
        m*=(-1)**(d-1)
        for i,b in enumerate(B(d-e)):
            z=m*b
            for h,v in enumerate(g):p[i+h]+=z*v
    for j in range(r+1):
        m=G(r,j,q)
        for k in range(j,min(j+l,npg(j,q)+1,s)):
            z=sub(j,k,q)
            if z:add(s-k,m*z,bl(k,0))
        k=j+l
        if k<s and k<=npg(j,q):add(s-k,m,el(j,q,l,k,0))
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
    x=sp.Symbol("x");f=sp.Poly.from_list(list(reversed(p)),gens=x)
    return sum(m*g.count_roots(-sp.oo,0) for g,m in f.sqf_list()[1])==f.degree()
n=0
for R in range(5,35):
    for r in range(2,R):
        for l in sorted(set([R-r,R-r+1,R,2*R])):
            for q in (2,3,8,64,512):
                if npg(r,q)<R:continue
                p=el(r,q,l,R,1);n+=1
                if not check(p):
                    print("FOUND",r,q,l,R,p,flush=True);raise SystemExit
    if R%3==0:print(R,n,round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>160:break
```

