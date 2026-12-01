```python
from math import comb, log, exp
from functools import lru_cache
from itertools import product
import numpy as np, random
from sympy import Poly, symbols
x=symbols('x')
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Parallel connection of pointed PG(d-1,q) and U(d,n) pages,
# optionally deleting the common point, then truncating.
def calc(pages,delete,r):
    dims=[d-1 for k,d,n in pages]
    full=(1,*dims)
    def retain(t):
        return not(delete and t[0]) or any(b and (k=='P' or b==d-1) for b,(k,d,v) in zip(t[1:],pages))
    ts=sorted([t for t in product(range(2),*(range(b+1) for b in dims))
               if retain(t) and sum(t)<r], key=sum)+[full]
    assert retain(full)
    fs={}
    for t in ts:
        w,*b=t
        s=min(sum(t),r)
        if not s:fs[t]=[1];continue
        f=[0]*(s+1);h=[0]*(s+1)
        for l,F in fs.items():
            u,*a=l
            if u>w or any(i>j for i,j in zip(a,b)):continue
            cnt=(-1)**(s-sum(l))
            for i,j,(k,d,v) in zip(a,b,pages):
                if k=='P':cnt*=Q(j,i,v)*v**((w-u)*i)
                elif w and j==d-1:cnt*=comb(v-1,i)
                else:cnt*=comb(j,i)
            e=s-sum(l)
            for i,c in enumerate(F):
                z=cnt*c;f[i]-=z
                if i+e+1<=s:f[i+e+1]+=z
                if t==full:h[i+e]+=z
        for i in range(s):f[i+1]+=f[i]
        fs[t]=f
    h=[v+z for v,z in zip(f,h)][:-1]
    p=h[:];g=[]
    for i in range((r-1)//2+1):
        a=p[i];g.append(a)
        for j in range(r-2*i):p[i+j]-=a*comb(r-1-2*i,j)
    assert not any(p) and min(g)>0
    return h,g
def test(g):
    d=len(g)-1;z=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*z) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if any(v.imag!=0 for v in rr):
        p=Poly.from_list(g[::-1],x)
        return sum(m for _,m in p.intervals())==d,0.
    rr=sorted(-v.real for v in rr);return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
rng=random.Random(878155); best=(1,None)
for i in range(1200):
    pages=[]
    for j in range(rng.choice([2,2,2,3,3,4])):
        d=rng.randint(2,7 if j<2 else 4);k=rng.choice('UP')
        v=rng.choice([2,3,16,101,8192]) if k=='P' else d+rng.choice([1,4,50,10000,10**9])
        pages.append((k,d,v))
    R=1+sum(d-1 for k,d,v in pages)
    if R<5:continue
    r=rng.randint(5,min(15,R));delete=rng.randrange(2)
    h,g=calc(pages,delete,r);ok,gap=test(g)
    if not ok:print("HIT",pages,delete,r,h,g);break
    if gap<best[0]:best=(gap,(pages,delete,r,g))
else:print("No hit for mixed parallel connections, point deletions and truncations. Closest:",best)
```
