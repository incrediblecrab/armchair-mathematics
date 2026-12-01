```python
from math import comb, log
from functools import lru_cache
import numpy as np
from random import Random
# q-analogue of paving: cover all (r-1)-subspaces uniquely by
# subspace blocks, allowing singleton (r-1)-subspace blocks.
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q) if q>1 else comb(n,k)
@lru_cache(None)
def aug(d,s,q):
    if not d:return (1,)
    f=[0]*(d+1)
    for k in range(d):
        w=Q(s,k,q)*(-1)**(d-k+1)
        for i,b in enumerate(aug(k,k,q)):
            for j in range(d-k+1):f[i+j]+=w*b
    return tuple(f)
@lru_cache(None)
def g(d,s,q):
    h=aug(d,s,q);v=[]
    for i in range(d//2+1):
        v.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(v)))
    return v
def check(g):
    if min(g)<=0:return -2
    l=np.array([log(v) for v in g]);l+=np.arange(len(g))*(l[0]-l[-1])/(len(g)-1)
    z=sorted(np.roots(np.exp(l-max(l))[::-1]),key=abs)
    if any(abs(a.imag)>abs(a)*1e-5 for a in z):return -1
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(1,);cnt=0;bad=0;examples=[]
rng=Random(519)
for r in range(5,23):
    d=r-1
    for n in (r+1,r+4,r+12,r+35):
        for q in (2,7,127):
            for it in range(15):
                s=rng.randint(d,n-1);t=rng.randint(d,n-1)
                if it%3==0:t=d
                c,e=(Q(s,d,q),Q(n,d,q)) if it%3==0 else (rng.randint(0,100),100)
                a,b,z=Q(s,d,q),Q(t,d,q),Q(n,d,q)
                v=[z*(c*b*x+(e-c)*a*y)-e*a*b*h for x,y,h in zip(g(d,s,q),g(d,t,q),g(d,n,q))]
                sep=check(v);cnt+=1
                if sep<0:
                    bad+=1
                    if len(examples)<15:examples.append((sep,r,n,q,s,t,it%3,c if it%3 else 0))
                elif sep<best[0]:best=(sep,r,n,q,s,t)
print(cnt,"q-paving formal mixtures:",bad,"alarms",examples,"best",best)
```

