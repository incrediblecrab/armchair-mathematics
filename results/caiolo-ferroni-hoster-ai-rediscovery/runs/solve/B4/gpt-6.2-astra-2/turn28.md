```python
from math import comb, log, exp
from functools import lru_cache
import random,time,itertools,numpy as np,sympy as sp

# Split matroids: start with U_{r,n} and impose |I intersect A_i|<=s_i.
# Compatible cuts remove disjoint corners of the hypersimplex, so their
# changes to the (valuative) flag vector add. Test both actual disjoint
# blocks and virtual endpoint counts allowed by the intersection bound.
C=lru_cache(None)
def binom(n,j):return comb(n,j) if 0<=j<=n else 0
@C
def poly(r,s,h,b):
    if not r:return (1,),(1,)
    acc=[0]*(r+2);end=[0]*(r+1)
    for i in range(r):
        d=r-i
        bools=sum(binom(h,a)*binom(b,i-a) for a in range(min(s-1,i)+1))
        inv=[]
        if bools:inv.append((i,i,0,bools))
        if i>=s and i-s<=b:inv.append((s,h,i-s,comb(b,i-s)))
        for k,N,B,z in inv:
            f=poly(i,k,N,B)[0];c=z*(-1)**(d-1)
            for l,v in enumerate(f):
                u=v*c;acc[l]+=u;acc[l+d+1]-=u;end[l+d]+=u
    for j in range(1,r+1):acc[j]+=acc[j-1]
    F=tuple(acc[:-1]);H=tuple(v-w for v,w in zip(F,end))
    assert H[-1]==0 and H[:-1]==H[-2::-1]
    return F,H[:-1]
@C
def gamma(r,s,h,b):
    H=poly(r,s,h,b)[1];g=[]
    for j in range((r+1)//2):
        g.append(H[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)
def test(g):
    if min(g)<=0:return -2
    a,b,c=g[:3]
    if len(g)==3:return (b*b-4*a*c)/b**2
    if len(g)==4:
        d=g[-1];return (b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d)/(b*b*c*c)
    k=len(g)-1;scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
rng=random.Random(741);best=(2,None);nt=0;bad=0;first=None;start=time.monotonic()
for it in range(150000):
    r=rng.randint(5,15);n=r+rng.choice([2,4,8,15,32,100,10**5])
    s=rng.randint(1,r-1);h=rng.choice([s+1,rng.randint(s+1,n-r+s-1),n-r+s-1])
    v=gamma(r,r,n,0);w=gamma(r,s,h,n-h)
    j=2*s-r
    if 2*h-n>j or j<0:upper=1
    else:
        upper=min(comb(n,j+1)//comb(h,j+1),comb(n,n-2*h+j+1)//comb(n-h,n-2*h+j+1))
        # Plotkin bound for a constant-weight code with this intersection.
        if h*h>j*n:upper=min(upper,n*(h-j)//(h*h-j*n))
    b=rng.choice([1,upper,max(1,upper//2)])
    g=tuple(x+b*(y-x) for x,y in zip(v,w))
    z=test(g);nt+=1
    if z<0:
        bad+=1
        if not first:first=(r,n,s,h,b,z)
        if b==1 or (j>=0 and h*b<=n):
            print("FOUND: disjoint blocks",r,n,s,h,b,g,flush=True);break
    if z>=0 and z<best[0]:best=z,(r,n,s,h,b)
    if it%200==0:
        if time.monotonic()-start>200:break
        if poly.cache_info().currsize>30000:poly.cache_clear();gamma.cache_clear()
print("Checks:",nt,"closest:",best,"virtual failures:",bad,first)
```
