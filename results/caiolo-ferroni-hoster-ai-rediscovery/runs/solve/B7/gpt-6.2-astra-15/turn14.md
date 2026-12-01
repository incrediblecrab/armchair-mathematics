```python
# Exhaust the patterns of actual coloop and q-cone extensions rather than
# sampling them. Normalize so the all-decreasing permutation has weight 1.
import numpy as np, math,time
from functools import lru_cache as memo
@memo(None)
def tables(d):
    I=np.arange(1<<max(0,d-1))
    return [(I&((1<<max(0,j-1))-1))|((I&~((1<<j)-1))<<1)|(1<<j if j<d else 0)
            for j in range(d+1)]
@memo(None)
def masks(r):
    S=[s for s in range(1<<(r-2)) if not s&(s>>1)]
    return [np.array([s for s in S if s.bit_count()==k]) for k in range((r-1)//2+1)]
best=(100,None);N=0;start=time.time()
def rec(a,qs,choices,lim):
    global N,best
    d=len(qs)+1
    if d>=5:
        G=[a[I].sum() for I in masks(d)];n=len(G)-1
        scale=math.exp((math.log(G[0])-math.log(G[-1]))/n)
        R=np.roots([b/G[0]*scale**i for i,b in enumerate(G)][::-1]);N+=1
        if max(abs(x.imag) for x in R)>1e-6*min(abs(R)):
            print('candidate',qs,G,R);raise SystemExit
        R=sorted(abs(R));sep=min(math.log(y/x) for x,y in zip(R,R[1:]))
        if sep<best[0]:best=sep,qs
    if d>=lim:return
    opts=choices if choices[0]!=0 else [1,max(t for t in (2,*qs) if t!=1)**2] # nested fields
    for q in opts:
        w=np.zeros(1<<d)
        for j,t in enumerate(tables(d)):
            w+=np.bincount(t,weights=a,minlength=len(w))*(float(q)**(j-d))
        rec(w,qs+(q,),choices,lim)
for Q,rank in [([1,1000003],13),([1,3,6561],10),([2,4,256],10)]:
    rec(np.ones(1),(),Q,rank)
print('polynomials probed',N,'closest',best,'sec',round(time.time()-start,1))
```
