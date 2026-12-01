```python
# Elongations, truncations and duals of parallel copies of projective
# geometries. A subset type (j,t) records span dimension and cardinality.
from functools import lru_cache as memo
from math import comb, log
import random,time,numpy as np,sympy as sp
@memo(None)
def qb(n,k,q):
    if k==0 or k==n:return 1
    return comb(n,k) if q==1 else qb(n-1,k-1,q)+q**k*qb(n-1,k,q)
@memo(None)
def g(d):return tuple((-1)**k*comb(d-k,k) for k in range(d//2+1))
def solve(p,q,m,k,r,dual,best):
    size=[m*(i if q==1 else (q**i-1)//(q-1)) for i in range(p+1)]
    # For primal, classify S; for dual classify complement C. Co-flats
    # are precisely complements whose restriction has no coloops.
    # In a dual elongation (elongate the dual), equivalently truncate primal
    # before dualizing. Here dual=True instead computes the dual of trunc
    # of elongation, which need have no nice coflat counts. Only do primal.
    assert not dual
    n=size[-1]; R=min(n,p+k); assert r<=R
    types=[]
    for j in range(p+1):
        for t in range(j,min(j+k-1,r-1,size[j])+1):
            types.append((t,j,t)) if j>0 or t==0 else None
        if size[j]>=j+k and j+k<r:types.append((j+k,j,size[j]))
    types.append((r,p,n))
    types.sort(reverse=True)
    @memo(None)
    def cnt(j,t,v,w):
        if j>v or t>w:return 0
        # choose larger span, then invert on subspaces containing old span
        if w==size[v]:return qb(p-j,v-j,q)
        return qb(p-j,v-j,q)*sum(qb(v-j,i-j,q)*(-1)**(v-i)*q**comb(v-i,2)*comb(size[i]-t,w-t)
                               for i in range(j,v+1))
    vals=[]
    for i,(d,j,t) in enumerate(types):
        c=r-d
        if not c:vals.append([1]);continue
        a=[(-1)**(c+1)*v for v in g(c-1)]
        for idx,(e,v,w) in enumerate(types[1:i],1):
            b=e-d
            if b<=0:continue
            cnt_=cnt(j,t,v,w)*(-1)**(b+1)
            for s,z in enumerate(g(b)):
                for l,f in enumerate(vals[idx]):a[s+l]+=cnt_*z*f
        vals.append(a)
    a=vals[-1];assert types[-1]==(0,0,0) and all(t>0 for t in a),(types,a)
    d=len(a)-1;s=(a[0]/a[-1])**(1/d)
    roots=np.roots([b/a[0]*s**k for k,b in enumerate(a)][::-1])
    if max(abs(x.imag) for x in roots)>1e-8:
        f=sp.Poly.from_list(list(a[::-1]),sp.Symbol('t'))
        if sum(m for _,m in f.intervals())<d:
            print('FOUND',p,q,m,k,r,a,f.intervals());raise SystemExit
    R=sorted(abs(x) for x in roots);sep=min(log(y/x) for x,y in zip(R,R[1:]))
    if sep<best[0]:return (sep,(p,q,m,k,r),a)
    return best
best=(100,None);N=0;start=time.time();rng=random.Random(137)
for it in range(6000):
    p=rng.randint(2,11);q=rng.choice([1,1,1,2,3,7,31]);m=rng.choice([1,1,2,4,30])
    n=m*(p if q==1 else (q**p-1)//(q-1))
    k=rng.randint(0,10)
    if min(n,p+k)<5:continue
    r=rng.randint(5,min(n,p+k))
    best=solve(p,q,m,k,r,False,best);N+=1
    if time.time()-start>110:break
print('sampled',N,'closest',best[:2], 'sec',round(time.time()-start,1))
```
