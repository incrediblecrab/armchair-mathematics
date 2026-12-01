```python
from math import comb, log, exp
from itertools import product
from functools import lru_cache
import random, numpy as np
from sympy import Poly, symbols, discriminant
x = symbols('x')

# Audit the apparent hit. Inside a whole uniform page, there is exactly ONE
# lower flat equal to that page (not binom(n-1,d-1) such flats).
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

def calc(pages,delete,r):
    dims=[d-1 for k,d,n in pages]
    full=(1,*dims)
    def retain(t):
        return not(delete and t[0]) or any(b and (k=='P' or b==d-1) for b,(k,d,v) in zip(t[1:],pages))
    ts=sorted([t for t in product(range(2),*(range(b+1) for b in dims))
               if retain(t) and sum(t)<r], key=sum)+[full]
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
                elif w and j==d-1 and not (u and i==j):cnt*=comb(v-1,i)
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
    d=len(g)-1
    if d<2:return True,1.
    z=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*z) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if all(v.imag==0 and v.real<0 for v in rr):
        rr=sorted(-float(v.real)*exp(z) for v in rr)
        ok=True
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            n,v=(-((a*b)**0.5)).as_integer_ratio()
            if (-1)**j*sum(c*n**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
    p=Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d,0.

h,g=calc([('U',7,1000000007),('U',2,10002),('U',3,4)],0,7)
print("Audited candidate:",g,"cubic discriminant sign",discriminant(Poly.from_list(g[::-1],x)).sign() if hasattr(discriminant(Poly.from_list(g[::-1],x)),'sign') else int(discriminant(Poly.from_list(g[::-1],x))>0))
print("Single untruncated U(3,4) and two triangles along a point:",calc([('U',3,4)],0,3),calc([('U',2,3)]*2,0,3))
rng=random.Random(878155); best=(1,None); ntest=0
for j in range(1200):
    pages=[]
    for _ in range(rng.choice([2,2,2,3,3,4])):
        d=rng.randint(2,7 if _<2 else 4);k=rng.choice('UP')
        v=rng.choice([2,3,16,101,8192]) if k=='P' else d+rng.choice([1,4,50,10000,10**9])
        pages.append((k,d,v))
    R=1+sum(d-1 for k,d,v in pages)
    if R<5:continue
    r=rng.randint(5,min(15,R));delete=rng.randrange(2)
    h,g=calc(pages,delete,r);ok,gap=test(g);ntest+=1
    if not ok:print("CORRECTED HIT",pages,delete,r,h,g);break
    if gap<best[0]:best=(gap,(pages,delete,r,g))
else:print(ntest,"corrected exact real-root checks passed; closest:",best)
```
