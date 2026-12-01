```python
from math import comb
from functools import cache
import numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def B(j):
    return [(-1)**i*comb(j-i,i) for i in range(j//2+1)]
@cache
def U(r,n,q,e):
    if r==0:return (1,)
    p=[0]*((r-e)//2+1)
    for j in range(r):
        m=(-1)**(r-j-1)*G(n,j,q)
        for i,b in enumerate(B(r-j-e)):
            for h,v in enumerate(U(j,j,q,0)):p[i+h]+=m*b*v
    return tuple(p)
def profile(r,n,h,q):
    x=U(r,n,q,1);y=U(r-1,r-1,q,0);z=U(r-1,h,q,0)
    A=G(h,r-1,q); C=G(n,r-1,q)
    return [A*(a-C*b)+C*c for a,b,c in zip(x,y,z)]
def roots(p):return np.sort_complex(-np.roots([c/p[0] for c in p[::-1]]))
r,n,q=9,27,128
for h in (8,9,10,12,16,19,21,24,25,26):
    p=profile(r,n,h,q)
    print("h",h,"relative constant",p[0]/(G(h,r-1,q)*U(r,n,q,1)[0]),"roots",roots(p))
p0=U(r,n,q,1)
for h in (9,10,12,14,16,19,21,24,25,26):
    delta=[a-G(h,r-1,q)*b for a,b in zip(U(r-1,h,q,0),U(r-1,r-1,q,0))]
    # A lifted rank metric code of minimum matrix rank h-r+2 gives this
    # many h-flats pairwise meeting in dimensions at most r-2 when 2h<=n.
    maxlift=q**((n-h)*(r-1)) if 2*h<=n else q**(h*(n-2*h+r-1)) if n-2*h+r-1>=1 else 1
    # coverage bound improved by pairwise disjointness of annihilators in the extremal cases
    pack=G(n,r-1,q)//G(h,r-1,q)
    for name,M in [('lift',maxlift),('pure',pack)]:
        found=None
        for i in range(101):
            num=M*i//100
            p=[a+num*c for a,c in zip(p0,delta)]
            zz=roots(p)
            if np.max(abs(zz.imag))>1.e-5:found=(i,zz);break
        print(h,name,"coverage",M*G(h,r-1,q)/G(n,r-1,q),"complex",found)
```
