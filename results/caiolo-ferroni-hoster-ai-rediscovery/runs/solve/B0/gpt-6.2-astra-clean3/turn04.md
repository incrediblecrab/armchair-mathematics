```python
import itertools, math, random, time
from functools import lru_cache
import numpy as np
start=time.monotonic(); random.seed(1971)
def gamma(P):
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
                for a,v in enumerate(hs[j]):
                    z=t*(-1)**d*v
                    for b in range(1,d): h[a+b]+=z
        hs.append(h)
    p=hs[-1][:];d=len(p)-1;g=[]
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
    z=sorted(abs(z.real));return min(b/a for a,b in zip(z,z[1:]))
# Each full block is a generic set on a subspace, where sums of
# whole subspaces have rank f(mask). Recurse over flat block types.
def flats(n,f):
    k=len(n);full=(1<<k)-1;r=f[full]
    @lru_cache(None)
    def rk(x):
        return min(f[m]+sum(x[i] for i in range(k) if not (m>>i)&1) for m in range(1<<k))
    types=[]
    for m in range(1<<k):
        # exactly these whole blocks lie in the flat; other selected points are independent over them.
        I=[i for i in range(k) if not (m>>i)&1]
        for vals in itertools.product(*(range(min(n[i],r-f[m]+1)) for i in I)):
            h=f[m]+sum(vals)
            if h>r:continue
            t=list(n)
            for i,a in zip(I,vals):t[i]=a
            t=tuple(t)
            if rk(t)!=h:continue
            good=True
            for i in I:
                v=list(t);v[i]+=1
                if rk(tuple(v))==h:good=False;break
            if good:types.append((h,t))
    types.sort()
    R=[];C=[]
    for i,(h,t) in enumerate(types):
        R.append(h)
        C.append({j:math.prod(math.comb(b,a) for a,b in zip(v,t)) for j,(_,v) in enumerate(types[:i+1]) if all(a<=b for a,b in zip(v,t))})
    return R,C
best=(float('inf'),);count=0
while time.monotonic()-start<210:
    k=random.choices([2,3,4],[.35,.60,.05])[0];r=random.randint(5,14)
    # random subspace arrangement: coordinate subspaces, followed by generic choices of a
    # subspace within each and truncation of the ambient span
    masks=random.choices(range(1,1<<k),k=random.randint(r,3*r))
    f0=[sum(bool(m&v) for v in masks) for m in range(1<<k)]
    a=[random.randint(1,max(1,f0[1<<i])) for i in range(k)]
    f=[min([r]+[f0[t]+sum(a[i] for i in range(k) if (m&~t)>>i&1) for t in range(1<<k) if t&m==t]) for m in range(1<<k)]
    if f[-1]<5 or min(f[1<<i] for i in range(k))==0:continue
    n=[f[1<<i]+random.choice([0,1,2,4,10,50,1000,10**6]) for i in range(k)]
    g=gamma(flats(n,f));v=rootstat(g);count+=1
    if v<best[0]:best=(v,(n,f),g)
    if v<0:break
print("Block generic subspaces", count, best)
```
