```python
from math import comb, log, exp
from functools import lru_cache
from itertools import product
import random, numpy as np
from sympy import Poly, symbols
x=symbols('x')
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Restrict a projective geometry to the union of subspaces K+U_i,
# with K,U_1,...,U_m independent. Flat types=(dim W, excess dims),
# W being the common intersection with K.
def book(k,pages,q,r):
    r=min(r,k+sum(pages))
    top=(k,)+tuple(pages)
    ts=sorted([t for t in product(*(range(d+1) for d in top)) if sum(t)<r],key=sum)+[top]
    f={}
    for t in ts:
        d0=min(r,sum(t)); w,*a=t
        if d0==0:f[t]=[1];continue
        s=[0]*(d0+1); corr=[0]*(d0+1)
        for low,F in f.items():
            u,*b=low
            if u>w or any(v>z for v,z in zip(b,a)):continue
            cnt=Q(w,u,q)*q**((w-u)*sum(b))
            for v,z in zip(b,a):cnt*=Q(z,v,q)
            d=d0-sum(low);cnt*=(-1)**d
            for j,c in enumerate(F):
                z=c*cnt;s[j]-=z
                if j+d+1<=d0:s[j+d+1]+=z
                if t==top:corr[j+d]+=z
        for j in range(1,d0+1):s[j]+=s[j-1]
        f[t]=s
    h=[v+z for v,z in zip(s,corr)][:-1]
    p=h[:];g=[]
    for i in range((r-1)//2+1):
        a=p[i];g.append(a)
        for j in range(r-2*i):p[i+j]-=a*comb(r-1-2*i,j)
    assert not any(p)
    return h,g
def test(g):
    d=len(g)-1
    z=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*z) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if any(v.imag!=0 for v in rr):
        p=Poly.from_list(g[::-1],x)
        return sum(m for _,m in p.intervals())==d,0.
    rr=sorted(-v.real for v in rr)
    return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
rng=random.Random(878154)
best=(1,None)
for i in range(600):
    k=rng.randint(1,6);pages=[rng.randint(1,5) for j in range(rng.choice([2,2,2,3,3,4]))]
    if k+sum(pages)<5:continue
    q=rng.choice([2,3,7,31,1024,65537])
    r=rng.randint(5,min(14,k+sum(pages)))
    h,g=book(k,pages,q,r);ok,gap=test(g)
    if not ok:
        print("HIT",k,pages,q,r,h,g);break
    if gap<best[0]:best=(gap,(k,pages,q,r,g))
else:print("No hit for projective modular joins/truncations. Closest:",best)
```

