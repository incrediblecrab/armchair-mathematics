```python
from functools import lru_cache as memo
from itertools import combinations
from math import comb, log, exp
import random, numpy as np
rng=random.Random(7415)
@memo(None)
def steps(d,aff):
    # flags of the cone, grouped by the last flat avoiding its vertex
    out=[]
    for mask in range(1<<d):
        R=[j+1 for j in range(d) if mask>>j&1]
        terms=[]
        for i in range(len(R)+1):
            if aff and i<len(R) and R[i]==1: continue
            B=R[:i]+[x-1 for x in R[i:]]
            t=sum(1<<(x-1) for x in set(B) if 0<x<d)
            terms.append((t,R[i-1] if i else 0))
        out.append(terms)
    return out
def cone(flags,d,q,aff):
    Q=[q**j for j in range(d+1)]
    return [sum(flags[t]*Q[j] for t,j in terms) for terms in steps(d,aff)]
@memo(None)
def weights(d):
    w=[[0]*(1<<(d-1)) for _ in range((d-1)//2+1)]
    full=(1<<(d-1))-1
    for s in range(1<<(d-2)):
        if s&(s>>1): continue
        row=w[s.bit_count()]; t=full^s; u=t
        while True:
            row[u]+=(-1)**((u^t).bit_count())
            if not u:break
            u=(u-1)&t
    return [[(j,x) for j,x in enumerate(row) if x] for row in w]
def gamma(flags,d):
    return [sum(flags[j]*x for j,x in row) for row in weights(d)]
def measure(h):
    if len(h)<3: return 1
    ls=(log(h[0])-log(h[-1]))/(len(h)-1)
    co=[exp(log(x)-log(h[0])+i*ls) for i,x in enumerate(h)]
    a=np.roots(co[::-1])
    if any(abs(x.imag)>abs(x)*1e-6 for x in a): return -1
    a=sorted(-x.real for x in a)
    return min((y-x)/y for x,y in zip(a,a[1:]))
best=(1,None); n=0
for it in range(5500):
    F=[1];d=1; last=1; params=[]
    # all q>1 are degrees in a tower of finite fields;
    # q=1 means append a coloop, not an affine cone
    for k in range(rng.randint(6,14)):
        a=rng.choice([1,1,last,last,2*last,4*last])
        if rng.randrange(3)==0 or a<last or last>=32 and a>last:
            q=1;aff=False
        else:
            last=a;q=2**a;aff=bool(rng.randrange(2))
        F=cone(F,d,q,aff); d+=1
        trunc=0
        if d>=10 or (d>=4 and rng.randrange(5)==0):
            trunc=rng.choice([1,1,1,2]); d-=trunc;F=F[:1<<(d-1)]
        params.append((q,aff,trunc))
        if d>=5 and k>=5:
            h=gamma(F,d); w=measure(h);n+=1
            if w<best[0]: best=w,params.copy()
            if w<0: print('candidate',d,params,h,flush=True);quit()
print(n,best)
```
