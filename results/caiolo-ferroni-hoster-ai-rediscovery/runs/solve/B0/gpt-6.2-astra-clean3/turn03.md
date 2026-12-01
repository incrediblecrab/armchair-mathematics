```python
import itertools, math, random, time
from functools import lru_cache
import numpy as np
start=time.monotonic()
@lru_cache(None)
def G(n,k,q):
    if k<0 or k>n:return 0
    if q==1:return math.comb(n,k)
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

# A book of projective geometries with common projective spine.
# u is the dimension in the spine; other dimensions are in the page quotients.
def book(s,bs,q,r):
    top=(s,*bs)
    T=sorted([t for t in itertools.product(*(range(a+1) for a in top)) if sum(t)<r], key=sum)+[top]
    R=[min(sum(t),r) for t in T]
    C=[]
    for i,t in enumerate(T):
        c={}
        for j,v in enumerate(T[:i+1]):
            if all(a<=b for a,b in zip(v,t)):
                c[j]=math.prod(G(b,a,q) for a,b in zip(v,t))*q**((t[0]-v[0])*sum(v[1:]))
        C.append(c)
    return R,C
def hcalc(P):
    R,C=P;hs=[]
    for i,(r,c) in enumerate(zip(R,C)):
        m={i:1}
        for j in sorted(c,reverse=True):
            z=m.get(j,0)
            if z:
                for k,v in C[j].items():
                    if k!=j:m[k]=m.get(k,0)-z*v
        h=[(-1)**r*m.get(0,0)]+[0]*max(0,r-1)
        for j,t in m.items():
            d=r-R[j]
            if d>=2:
                p=hs[j]; z=t*(-1)**d
                for a,v in enumerate(p):
                    for b in range(1,d): h[a+b]+=z*v
        hs.append(h)
    return hs[-1]
def gam(h):
    p=h[:];d=len(p)-1;g=[]
    for k in range(d//2+1):
        a=p[k];g.append(a)
        for i in range(d-2*k+1):p[k+i]-=a*math.comb(d-2*k,i)
    assert not any(p)
    return g
def rootstat(g):
    if len(g)<3:return float('inf')
    u=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    z=np.roots([math.exp(math.log(v)+i*u-math.log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(z.imag))>1.e-6:return -float(max(abs(z.imag)))
    z=sorted(abs(z.real))
    return min(b/a for a,b in zip(z,z[1:]))
random.seed(432)
best=(float('inf'),);count=0
for _ in range(2400):
    s=random.randrange(0,6);bs=tuple(sorted(random.choices(range(1,6),k=random.choice([2,2,3,3,4]))))
    if math.prod(b+1 for b in (s,*bs))>490 or s+sum(bs)<5:continue
    q=random.choice([2,3,7,31,257,65537]);r=random.randint(5,min(14,s+sum(bs)))
    if time.monotonic()-start>165:break
    P=book(s,bs,q,r);g=gam(hcalc(P));stat=rootstat(g);count+=1
    if stat<best[0]:best=(stat,(s,bs,q,r),g)
    if stat<0:break
print("projective books and truncations",count,best)
```

