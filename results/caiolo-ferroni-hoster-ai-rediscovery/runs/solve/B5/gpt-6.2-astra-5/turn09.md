```python
from math import comb
from functools import lru_cache as memo
from random import Random
import numpy as np
rng=Random(601)
def ch(n,k):return comb(n,k) if 0<=k<=n else 0
@memo(None)
def ker(k):return [(-1)**(1+k+j)*comb(k-j,j) for j in range(k//2+1)]
def poly(rows,d,aug):
    a=[0]*((d+aug-1)//2+1)
    for s,b in enumerate(rows[:d]):
        for i,v in enumerate(b):
            for j,w in enumerate(ker(d-s+aug-1)):a[i+j]+=v*w*(1 if aug else -1)
    return tuple(a)
@memo(None)
def B(r):
    if not r:return (1,)
    return poly([[comb(r,i)*v for v in B(i)] for i in range(r)],r,1)
@memo(None)
def UC(r,n):
    return poly([[comb(n,i)*v for v in B(i)] for i in range(r)],r,0)
def rows(r,n,s,h,F):
    # For rank <r in trunc_r(U_{s,h} + Boolean(n-h)).
    a=[]
    for k in range(r):
        c=sum(ch(h,i)*ch(n-h,k-i) for i in range(min(s,k+1)))
        row=[v*c for v in B(k)]
        if k>=s:
            w=ch(n-h,k-s)
            if w:
                for j,v in enumerate(F[k-s]):row[j]+=w*v
        a.append(row)
    return a
@memo(None)
def diff(r,n,s,h):
    F=[]
    for j in range(min(n-h,r-1-s)+1):
        F.append(poly(rows(s+j,h+j,s,h,F),s+j,1))
    v=poly(rows(r,n,s,h,F),r,0)
    return tuple(a-b for a,b in zip(v,UC(r,n)))
def screening(g):
    if min(g)<=0:return True
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    import math
    log=[math.log(c) for c in g];s=(log[0]-log[-1])/(len(g)-1)
    l=[v+i*s for i,v in enumerate(log)]
    zs=np.roots([math.exp(v-max(l)) for v in l[::-1]])
    return any(abs(z.imag)>1e-6*abs(z) for z in zs)
least=(1e100,None);total=0
for it in range(5200):
    r=rng.choice([5,6,7,8,9,10,12,15,20,25]);n=rng.choice([r+3,2*r,3*r,5*r,rng.randint(r+4,200)])
    s=rng.randint((r+1)//2,r-1);a=2*s-r
    h=rng.randint(s+1,min(n-r+s-1,(n+a)//2)) if min(n-r+s-1,(n+a)//2)>s else s+1
    # Number of equal-size subsets of an n-set with pair intersections <=a.
    # Johnson bound (iterated floor).
    bound=(n-a)//(h-a)
    for j in reversed(range(a)):bound=(n-j)*bound//(h-j)
    # Disjoint sets of size h-a in the dual design may give a sharper bound.
    t=n-2*h+a
    if 0<=t<n-h:
        b=(n-t)//(n-h-t)
        for j in reversed(range(t)):b=(n-j)*b//(n-h-j)
        bound=min(bound,b)
    delta=diff(r,n,s,h);g0=UC(r,n)
    for m in {bound,max(1,bound//2),max(1,bound//10),1}:
        g=tuple(x+m*y for x,y in zip(g0,delta));total+=1
        if len(g)==3 and min(g)>0:
            rat=g[1]**2/(4*g[0]*g[2])
            if rat<least[0]:least=(rat,(r,n,s,h,m))
        if screening(g):
            import sympy as sp
            p=sp.Poly.from_list(list(g[::-1]),sp.Symbol('t'))
            if min(g)<0 or sum(k for _,k in p.intervals())<p.degree():
                print("Potential target (design existence NOT checked):",r,n,s,h,m,bound,g);raise SystemExit
print("Single-type split-matroid packing parameter screens (including formal bounds):",total,"no target; least quadratic ratio",least)
```
