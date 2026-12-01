```python
from math import comb,log,exp
from functools import lru_cache
import numpy as np
import sympy as sp
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# Inside K^(a+k+b), take all GF(q)-rational points on the first
# a+k coordinates and all K-rational points on the last k+b coordinates.
# K=GF(q^e). Flats are classified by:
# d = dimension projected outside the large-field block;
# y = dimension of the flat in that block;
# j = rational intersection dimension inside the k shared coordinates.
def study(q,Q):
    @C
    def yn(k,b,y,j):
        return gb(k,j,q)*sum((-1)**u*q**comb(u,2)*gb(k-j,u,q)*
                             gb(k+b-j-u,y-j-u,Q) for u in range(min(y-j,k-j)+1))
    @C
    def poly(a,k,b,r):
        if not r:return (1,),(1,)
        acc=[0]*(r+2);end=[0]*(r+1)
        for y in range(min(k+b,r-1)+1):
            for j in range(min(k,y)+1):
                w=yn(k,b,y,j)
                if not w:continue
                for d in range(min(a,r-1-y)+1):
                    i=d+y;s=r-i
                    c=w*gb(a,d,q)*q**((k-j)*d)*(-1)**(s-1)
                    for t,v in enumerate(poly(d,j,y-j,i)[0]):
                        acc[t]+=c*v;acc[t+s+1]-=c*v;end[t+s]+=c*v
        for t in range(1,r+1):acc[t]+=acc[t-1]
        f=tuple(acc[:-1]);h=tuple(x-z for x,z in zip(f,end))
        assert not h[-1] and h[:-1]==h[-2::-1] and f==f[::-1]
        return f,h[:-1]
    return poly
def test(h):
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
best=(2,None);n=0
for q,e in [(2,2),(2,3),(2,8),(2,24),(5,2),(5,4),(31,2),(31,4),(257,2),(257,4)]:
    poly=study(q,q**e)
    for a in range(1,7):
        for k in range(1,8):
            for b in range(4):
                for r in range(5,min(14,a+k+b)+1):
                    f,h=poly(a,k,b,r);s=test(h);n+=1
                    if s<best[0]:best=s,(q,e,a,k,b,r)
                    if s<0:print("FOUND",best,h);quit()
    poly.cache_clear()
print("Certified real:",n,"closest:",best)
```
