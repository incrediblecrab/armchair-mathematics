```python
from math import comb,prod,log,exp
from functools import lru_cache
import random,time,numpy as np,sympy as sp

# Project every GF(q)-rational point of A+B by a generic linear map to
# K^a + K^b which sends A and B into their respective output blocks.
# Rado's theorem on independent representatives of vector subspaces
# gives the rank of Y as min(dim Y, dim Y-dim(Y cap A)+a,
# dim Y-dim(Y cap B)+b, a+b). We may truncate further.
def study(q,a,b):
    C=lru_cache(None)
    @C
    def gb(n,k):
        if not k or k==n:return 1
        return gb(n-1,k-1)+q**k*gb(n-1,k)
    @C
    def gl(n):return prod(q**n-q**j for j in range(n))
    @C
    def poly(A,B,C0,r):
        if not r:return (1,),(1,)
        acc=[0]*(r+2);end=[0]*(r+1)
        for u in range(A+1):
            for v in range(B+1):
                e=max(0,u-a,v-b)
                if (u-a==e and u!=A) or (v-b==e and v!=B):continue
                k=u+v-e
                if k>=r:continue
                zz=gb(A,u)*gb(B,v)
                for t in range(min(A-u,B-v,r-1-k)+1):
                    z=zz*gb(A-u,t)*gb(B-v,t)*gl(t)
                    for l in range(min(C0,r-1-k-t)+1):
                        i=k+t+l;d=r-i
                        w=z*gb(C0,l)*q**((A+B-u-v-t)*l)*(-1)**(d-1)
                        for j,h in enumerate(poly(u,v,t+l,i)[0]):
                            y=w*h;acc[j]+=y;acc[j+d+1]-=y;end[j+d]+=y
        for j in range(1,r+1):acc[j]+=acc[j-1]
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
rng=random.Random(741);best=(2,None);nt=0;start=time.monotonic()
for it in range(100000):
    a=rng.randint(1,9);b=rng.randint(max(1,5-a),9);q=rng.choice([2,4,13,257,2**20])
    A=a+rng.choice([0,1,2,4,8]);B=b+rng.choice([0,1,2,4,8]);p=study(q,a,b)
    for r in range(5,min(14,a+b)+1):
        f,h=p(A,B,0,r);s=test(h);nt+=1
        if s<best[0]:best=s,(q,a,b,A,B,r)
        if s<0:print("FOUND",q,a,b,A,B,r,h,flush=True);quit()
    p.cache_clear()
    if it%10==0 and time.monotonic()-start>210:break
print("Certified real:",nt,"closest:",best)
```
