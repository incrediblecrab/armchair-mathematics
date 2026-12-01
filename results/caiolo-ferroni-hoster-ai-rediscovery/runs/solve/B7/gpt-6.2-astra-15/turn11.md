```python
# Cographic and other duals of parallel extensions. Represent each original
# point by a parallel class. A union of sub-multisets is cyclic iff every
# singleton class in it is a non-coloop of its support. Compute intervals
# downward in the cyclic-set lattice, i.e. upward in the dual flat lattice.
from functools import lru_cache as memo
from itertools import product, permutations
from math import comb,log,prod
import numpy as np,sympy as sp,random,time
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def vectorrank(V):
    b={}
    for v in V:
        while v:
            k=v.bit_length()
            if k not in b:b[k]=v;break
            v^=b[k]
    return len(b)
def run(cols,M):
    m=len(M);dims=[vectorrank([v for i,v in enumerate(cols) if s>>i&1]) for s in range(1<<m)]
    coloop=[sum(1<<i for i in range(m) if (s>>i&1) and dims[s^(1<<i)]!=dims[s]) for s in range(1<<m)]
    @memo(None)
    def H(c):
        supp=sum(1<<i for i,b in enumerate(c) if b)
        r=sum(c)-dims[supp]
        if not r:return (1,)
        a=[(-1)**(r+1)*v for v in g(r-1)]
        for w in product(*(range(v+1) for v in c)):
            t=sum(1<<i for i,b in enumerate(w) if b)
            j=r-sum(w)+dims[t]
            if j<=0 or j>=r or any(w[i]==1 and coloop[t]>>i&1 for i in range(m)):continue
            u=(-1)**(j+1)*prod(comb(x,y) for x,y in zip(c,w))
            for k,b in enumerate(g(j)):
                for l,e in enumerate(H(w)):a[k+l]+=u*b*e
        return tuple(a)
    out=H(M);H.cache_clear()
    return out
rng=random.Random(236);start=time.time();best=(100,None);N=0
for it in range(2000):
    m=rng.randint(3,8);p=rng.randint(2,min(m,5))
    if m>=2**p:continue
    cols=rng.sample(range(1,2**p),m);M=tuple(rng.choices([1,2,3,4],weights=[5,4,2,1],k=m))
    if sum(M)-vectorrank(cols)<5 or prod(c+1 for c in M)>6000:continue
    if any(c==1 and vectorrank(cols[:i]+cols[i+1:])!=vectorrank(cols) for i,c in enumerate(M)):continue
    a=run(cols,M);d=len(a)-1;s=(a[0]/a[-1])**(1/d);N+=1
    R=np.roots([b/a[0]*s**i for i,b in enumerate(a)][::-1])
    if max(abs(x.imag) for x in R)>1e-8:
        f=sp.Poly.from_list(list(a[::-1]),sp.Symbol('t'))
        if sum(m for _,m in f.intervals())<d:
            print('FOUND',cols,M,a,f.intervals());break
    R=sorted(abs(R));sep=min(log(y/x) for x,y in zip(R,R[1:]))
    if sep<best[0]:best=sep,(cols,M)
    if time.time()-start>85:break
print('sampled',N,'closest',best,'seconds',round(time.time()-start,1))
```
