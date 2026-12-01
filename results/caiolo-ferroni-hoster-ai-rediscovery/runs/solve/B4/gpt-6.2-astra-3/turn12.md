```python
from math import comb
from functools import cache
import time, numpy as np
start=time.monotonic()
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if k in (0,n):return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def path(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
# Full Q-core of dimension h; l rational dimensions in the core,
# j independent rational dimensions outside. Intersect each flat with
# the core first, then project its rational points along the core.
@cache
def core(h,l,q,Q):
    c=[]
    for k in range(h+1):
        for s in range(min(l,k)+1):
            m=G(l,s,q)*sum((-1)**i*q**comb(i,2)*G(l-s,i,q)*G(h-s-i,k-s-i,Q) for i in range(min(l-s,k-s)+1))
            if m:c.append((k,s,m))
    return c
@cache
def gamma(h,l,j,q,Q):
    if not h+j:return ((1,),(1,))
    a=[[0]*((h+j-e)//2+1) for e in range(2)]
    for k,s,m in core(h,l,q,Q):
        for t in range(j+1):
            d=h+j-k-t
            if not d:continue
            u=gamma(k,s,t,q,Q)[0]
            m1=m*G(j,t,q)*q**((l-s)*t)*(-1)**(d-1)
            for e in range(2):
                for i,v in enumerate(path(d-e)):
                    z=m1*v
                    for y,b in enumerate(u):a[e][i+y]+=z*b
    return tuple(map(tuple,a))
n=0;best={}
for r in range(5,31):
    for h in range(1,r):
        j=r-h
        for l in sorted(set([0,h,h//2, max(0,h-2)])):
            for q in (2,5,16):
                for Q in (q**2,q**4,q**16):
                    p=gamma(h,l,j,q,Q)[1];n+=1
                    z=np.roots([c/p[0] for c in p[::-1]])
                    if np.max(abs(z.imag))>1.e-7*max(1.,max(abs(z))):
                        print("inspect",h,l,j,q,Q,p,flush=True)
                        raise SystemExit
                    z=np.sort(-z.real);mesh=np.min(z[1:]/z[:-1])
                    if mesh<best.get(r,(1.e100,))[0]:best[r]=(float(mesh),h,l,j,q,Q)
    print("rank",r,"checked",n,"best",best[r],"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>145:break
```

