```python
from math import comb, log, exp
from functools import lru_cache
import numpy as np
import sympy as sp

# Free products M square N.  Below the separator E(M) a proper flat
# has the form X union Y, with X a proper flat of M and
# nullity_N(Y)<rk(M)-rk(X); its restriction is (M|X) + Boolean(Y).
# Flats containing E(M) restrict to M square (N|Y), Y a flat of N.
C=lru_cache(None)
@C
def gb(n,k,q):
    return 1 if k==0 or k==n else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# a positive parameter q denotes projective geometry (1 = Boolean);
# a negative parameter -n denotes U_{r,n}.
def size(r,q):
    return -q if q<0 else r if q==1 else (q**r-1)//(q-1)
def number(r,i,q):
    return (comb(-q,i) if q<0 else gb(r,i,q)) if i<r else 1
def low(q):
    return max(1,q)
@C
def span(r,q,j):
    if j<r:return 0
    if q<0:return comb(-q,j)
    if q==1:return int(r==j)
    return comb(size(r,q),j)-sum(gb(r,i,q)*span(i,q,j) for i in range(r))
@C
def eligible(r,q,j,slack):
    return sum(number(r,i,q)*span(i,low(q) if i<r else q,j)
               for i in range(max(0,j-slack+1),min(r,j)+1))

# Input is the proper-lower-flat inventory. Proposition 4.6 gives F;
# combining with 4.7 shortens its geometric sum by one to give H.
def polys(r,inventory):
    if not r:return (1,),(1,)
    acc=[0]*(r+2);end=[0]*(r+1)
    for i,z,f in inventory:
        d=r-i
        c=z*(-1)**(d-1)
        for k,v in enumerate(f):
            acc[k]+=c*v;acc[k+d+1]-=c*v
            end[k+d]+=c*v
    for i in range(1,r+1):acc[i]+=acc[i-1]
    f=tuple(acc[:-1]);h=tuple(x-y for x,y in zip(f,end))
    assert h[-1]==0 and h[:-1]==h[-2::-1] and f==f[::-1]
    return f,h[:-1]

@C
def direct(a,q,b):
    if not a+b:return (1,)
    return polys(a+b,((i+j,number(a,i,q)*comb(b,j),
                       direct(i,q if i==a else low(q),j))
                   for i in range(a+1) for j in range(b+1) if i+j<a+b))[0]

@C
def free(a,p,b,q):
    inv=[]
    for i in range(a):
        for j in range(a+b-i):
            z=eligible(b,q,j,a-i)*number(a,i,p)
            if z:inv.append((i+j,z,direct(i,low(p),j)))
    for i in range(b):
        inv.append((a+i,number(b,i,q),free(a,p,i,low(q))[0]))
    return polys(a+b,inv)
def certify(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    k=len(g)-1
    if k==2:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
best=(2,None);count=0
for a in range(1,10):
    for b in range(1,10):
        if not 5<=a+b<=15:continue
        for p in (1,2,7,257,65537,-(a+1),-50,-10**6):
            for q in (1,2,7,257,65537,-(b+1),-50,-10**6):
                f,h=free(a,p,b,q)
                s=certify(h);count+=1
                if s<best[0]:best=s,(a,p,b,q)
                if s<0:print("FOUND:",best,h,flush=True);quit()
print("Certified real:",count,"closest:",best)
```
