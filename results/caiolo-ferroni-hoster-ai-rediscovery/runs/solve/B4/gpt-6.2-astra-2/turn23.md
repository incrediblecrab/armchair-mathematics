```python
from math import comb, log, exp
from functools import lru_cache
from collections import Counter
from itertools import product
import random,time,numpy as np,sympy as sp

# Union of the three projective geometries on pairwise disjoint subspaces
# A_i. The sole space of relations between the three blocks has dimension t:
# V=(A_1 +direct A_2 +direct A_3)/{(u,u,u):u in GF(q)^t}.
def study(q):
    C=lru_cache(None)
    @C
    def gb(n,k):
        if k<0 or k>n:return 0
        if not k or k==n:return 1
        return gb(n-1,k-1)+q**k*gb(n-1,k)
    @C
    def triple(n,a,b,c):
        if max(a+b,a+c,b+c)>n:return 0
        z=gb(n,a)*gb(n-a,b)*q**(a*b)
        return z*sum((-1)**(i+j)*q**(comb(i,2)+comb(j,2))*gb(a,i)*gb(b,j)*gb(n-i-j,c-i-j)
                     for i in range(min(c,a)+1) for j in range(min(c-i,b)+1))
    @C
    def layer(A,t,cap):
        counts=Counter()
        for u in range(min(t,cap//2)+1):
            n=t-u
            for z in product(range(n+1),repeat=3):
                i=2*u+sum(z)
                if i>cap:continue
                N=triple(n,*z)*gb(t,u)
                if not N:continue
                for d in product(*(range(min(cap-i,a-t)+1) for a in A)):
                    rank=i+sum(d)
                    if rank>cap:continue
                    mult=N
                    for a,b,v in zip(A,z,d):mult*=gb(a-t,v)*q**((n-b)*v)
                    x=tuple(sorted(u+b+v for b,v in zip(z,d)))
                    counts[rank,x,u]+=mult
        return tuple((i,x,u,z) for (i,x,u),z in counts.items())
    @C
    def poly(A,t,r):
        if not r:return (1,),(1,)
        acc=[0]*(r+2);end=[0]*(r+1)
        for i,x,u,z in layer(A,t,r-1):
            d=r-i;c=z*(-1)**(d-1)
            for k,v in enumerate(poly(x,u,i)[0]):
                e=c*v;acc[k]+=e;acc[k+d+1]-=e;end[k+d]+=e
        for k in range(1,r+1):acc[k]+=acc[k-1]
        f=tuple(acc[:-1]);h=tuple(x-z for x,z in zip(f,end))
        assert not h[-1] and h[:-1]==h[-2::-1] and f==f[::-1]
        return f,h[:-1]
    return poly
def test(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    a,b,c=g[:3]
    if len(g)==3:return (b*b-4*a*c)/(b*b)
    if len(g)==4:
        d=g[3];return (b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d)/(b*b*c*c)
    k=len(g)-1;scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
best=(2,None);nt=0; start=time.monotonic(); rng=random.Random(741)
for q in [2,13,257,2**20]:
    poly=study(q)
    for it in range(200):
        t=rng.randint(1,7);A=tuple(sorted(t+rng.randint(0,5) for j in range(3)))
        for r in range(5,min(14,sum(A)-t)+1):
            h=poly(A,t,r)[1];s=test(h);nt+=1
            if s<best[0]:best=s,(q,A,t,r)
            if s<0:print("FOUND",q,A,t,r,h,flush=True);quit()
    poly.cache_clear()
print("Certified real:",nt,"closest:",best)
```
