```python
from math import comb,log,exp
from functools import lru_cache
import random,numpy as np
from collections import Counter

# Points of PG(r-1,q) whose last nonzero coordinate belongs to an allowed set.
# A flat has a pivot set S; it is spanned iff max(S) is allowed.
def calc(bits,q,cap):
    r=len(bits)
    @lru_cache(None)
    def sub(b):
        # Count all subspaces by the restricted bit pattern on their pivot sets.
        if not b:return {():1}
        out=Counter(sub(b[:-1]))
        for s,m in sub(b[:-1]).items():out[s+(b[-1],)]+=m*q**(len(b)-1-len(s))
        return out
    @lru_cache(None)
    def aug(b,cap):
        if not cap:return (1,)
        d=[0]*(cap+2)
        for t,m in sub(b).items():
            if len(t)>=cap or (t and not t[-1]):continue
            gap=cap-len(t); w=m*(-1)**(gap+1)
            for k,v in enumerate(aug(t,len(t))):d[k]+=w*v;d[k+gap+1]-=w*v
        a=0
        for k in range(cap+1):a+=d[k];d[k]=a
        return tuple(d[:-1])
    h=list(aug(bits,cap))
    for t,m in sub(bits).items():
        if len(t)>=cap or (t and not t[-1]):continue
        gap=cap-len(t)
        for k,v in enumerate(aug(t,len(t))):h[k+gap]+=(-1)**gap*m*v
    assert h.pop()==0 and h==h[::-1]
    g=[]
    for k in range((cap+1)//2):
        g.append(h[k])
        for a in range(cap-2*k):h[k+a]-=g[-1]*comb(cap-1-2*k,a)
    sub.cache_clear();aug.cache_clear()
    return g
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(741);best=1;ct=0
for it in range(1400):
    r=rr.randint(5,14);p=rr.uniform(.05,.95);q=rr.choice([2,4,16,256,65536])
    bits=tuple(int(rr.random()<p) for _ in range(r-1))+(1,)
    cap=rr.randint(5,r);g=calc(bits,q,cap);v=score(g);ct+=1
    if v<best:best=v;ex=bits,q,cap,g
    if v<0:break
print("searched",ct,"closest",best,ex[:3])
if best<0:print(ex[-1])
```
