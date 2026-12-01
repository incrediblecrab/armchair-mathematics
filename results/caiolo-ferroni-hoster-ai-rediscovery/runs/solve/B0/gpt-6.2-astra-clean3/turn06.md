```python
import itertools, math, random, time
from functools import lru_cache
import numpy as np
start=time.monotonic(); random.seed(621345)
@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def U(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
def calc(R,C):
    F=[]
    for i,(r,c) in enumerate(zip(R,C)):
        if not i:F.append([1]);continue
        last=i==len(R)-1
        g=[0]*((r-last)//2+1)
        for j,v in c.items():
            if j==i:continue
            d=r-R[j];coef=v if d%2 else -v
            for b,y in enumerate(U(d-last)):
                m=y*coef
                for a,p in enumerate(F[j]):g[a+b]+=m*p
        F.append(g)
    return F[-1]
def stat(g):
    if len(g)<3 or not g[-1]:return float('inf')
    u=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    z=np.roots([math.exp(math.log(v)+i*u-math.log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(z.imag))>1.e-6:return -float(max(abs(z.imag)))
    z=sorted(abs(z.real));return min(b/a for a,b in zip(z,z[1:]))
# Truncated PG blocks with a base point shared by all pages.
# t_i is rank after projecting along base when the base is contained;
# otherwise it is rank itself. Page rank after truncation is b_i+1.
def pages(bs,ns,qs,cap):
    top=(1,*bs)
    T=sorted([t for t in itertools.product(range(2),*(range(b+1) for b in bs)) if sum(t)<cap],key=sum)+[top]
    R=[min(sum(t),cap) for t in T];C=[]
    for i,t in enumerate(T):
        c={}
        for j,u in enumerate(T[:i+1]):
            if any(a>b for a,b in zip(u,t)):continue
            z=1
            for a,b,bb,nn,q in zip(u[1:],t[1:],bs,ns,qs):
                if t[0] and b==bb:
                    if u[0] and a==bb:continue
                    b=nn
                z*=Q(b,a,q)
                if t[0] and not u[0]:z*=q**a
            c[j]=z
        C.append(c)
    return calc(R,C)
count=0;best=(float('inf'),)
while time.monotonic()-start<210:
    k=random.choices([2,3,4],[.65,.32,.03])[0]
    bs=[random.randint(1,8) for _ in range(k)]
    if math.prod(v+1 for v in bs)>520 or sum(bs)<4:continue
    ns=[b+random.choice([0,0,0,1,2,6,15]) for b in bs]
    qs=random.choices([1,2,3,5,11,101,503,4099,65537],k=k)
    cap=random.randint(5,min(sum(bs)+1,19))
    g=pages(bs,ns,qs,cap);v=stat(g);count+=1
    if v<best[0]:best=v,(bs,ns,qs,cap)
    if v<0:
        print("candidate",best,g);break
print("parallel connections",count,best)
```
