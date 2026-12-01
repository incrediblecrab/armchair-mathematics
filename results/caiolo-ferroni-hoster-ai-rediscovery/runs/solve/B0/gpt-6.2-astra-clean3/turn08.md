```python
import itertools, math, random, time
from functools import lru_cache
import numpy as np
start=time.monotonic(); random.seed(623102)
@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def U(d):return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
@lru_cache(None)
def inside(x,c,a,f,p,q):
    return Q(c,f,p)*sum((-1)**i*p**(i*(i-1)//2)*Q(c-f,i,p)*Q(x-f-i,a-f-i,q) for i in range(min(c-f,a-f)+1))
def calc(s,b,p,q,cap,extra):
    # large-field spine, glued to a small-field geometry along the subgeometry
    # of the spine; the larger-field page has extra directions as well.
    top=(s,s,extra,b)
    sp=[(x,c) for x in range(s+1) for c in range(x+1) if inside(s,s,x,c,p,q)>0]
    T=sorted([(x,c,e,t) for x,c in sp for e in range(extra+1) for t in range(b+1) if x+e+t<cap],key=lambda v:v[0]+v[2]+v[3])+[top]
    F=[]
    for i,(x,c,e,t) in enumerate(T):
        if not i:F.append([1]);continue
        last=i==len(T)-1;r=cap if last else x+e+t
        g=[0]*((r-last)//2+1)
        for j,(a,f,h,k) in enumerate(T[:i]):
            if a>x or f>c or h>e or k>t:continue
            co=inside(x,c,a,f,p,q)*Q(e,h,q)*q**((x-a)*h)*Q(t,k,p)*p**((c-f)*k)
            if not co:continue
            d=r-(a+h+k);v=co if d%2 else -co
            for z,y in enumerate(U(d-last)):
                m=v*y
                for l,w in enumerate(F[j]):g[l+z]+=w*m
        F.append(g)
    return F[-1]
def stat(g):
    u=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    z=np.roots([math.exp(math.log(v)+i*u-math.log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(z.imag))>1.e-6:return -float(max(abs(z.imag)))
    z=sorted(abs(z.real));return min(b/a for a,b in zip(z,z[1:]))
best=(float('inf'),);count=0
while time.monotonic()-start<210:
    s=random.randint(2,11);b=random.randint(1,8);e=random.choice([0,0,1,2,3])
    if s+b+e<5:continue
    p=random.choice([2,3,7,17,101,503]);q=p**random.choice([2,3,4,8,12])
    cap=random.randint(5,min(s+b+e,18))
    g=calc(s,b,p,q,cap,e);v=stat(g);count+=1
    if v<best[0]:best=v,(s,b,p,q,cap,e)
    if v<0:
        print("candidate",best,g);break
print("mixed-field amalgams",count,best)
```
