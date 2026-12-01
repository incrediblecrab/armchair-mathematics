```python
# A q-cone over an F_q-represented matroid takes an apex and all q lifts
# of each old point. Flats containing the apex project to old flats with
# rank down by one. Other rank-k flats are graphs of linear functionals
# on old rank-k flats, with q^k choices. A 1-cone means adding a coloop.
# This gives an exact flag-f-vector transformation, even for enormous q.
import numpy as np
from functools import lru_cache
from itertools import product
from math import comb,log,exp
@lru_cache(None)
def cone_indices(r):  # old rank r
    rows=[([],[],[]) for k in range(r+1)]
    for s in range(1<<r):
        a=[i+1 for i in range(r) if s>>i&1]
        for j in range(len(a)+1):
            k=a[j-1] if j else 0
            ranks=a[:j]+[v-1 for v in a[j:]]
            t=sum(1<<(i-1) for i in set(ranks) if 0<i<r)
            rows[k][0].append(s); rows[k][1].append(t)
    return [(np.array(x,int),np.array(y,int)) for x,y,_ in rows]
def cone(f,r,q):
    b=np.zeros(1<<r,dtype=object)
    for k,(rows,inds) in enumerate(cone_indices(r)):
        # Given s and last pre-apex rank k, the cut j is unique.
        b[rows]+=q**k*f[inds]
    return b
@lru_cache(None)
def groups(r):
    full=(1<<(r-1))-1
    return [[full^i for i in range(1<<max(0,r-2)) if not i&(i<<1) and i.bit_count()==k]
            for k in range((r-1)//2+1)]
def gamma(f,r):
    a=f.copy()
    for i in range(r-1):
        z=a.reshape(-1,2,1<<i);z[:,1,:]-=z[:,0,:]
    return [int(sum(a[g])) for g in groups(r)]
def roots(h):
    s=(log(h[0])-log(h[-1]))/(len(h)-1)
    logs=[log(v)+s*i if v else -1e100 for i,v in enumerate(h)]
    return np.roots([exp(z-max(logs)) for z in reversed(logs)])
def check(h):
    if len(h)<3:return None
    if len(h)==3:
        if h[1]*h[1]<4*h[0]*h[2]: return 'NEGATIVE DISCRIMINANT'
        return None
    rr=roots(h)
    if any(abs(z.imag)>1e-5*max(1e-25,abs(z)) for z in rr):
        from sympy import Poly, symbols
        p=Poly.from_list(h[::-1],symbols('t')).sqf_part()
        if p.count_roots()<p.degree():return 'STURM'
def scan(q,maxr):
    n=0;best=(1e10,None)
    def rec(f,r,w):
        nonlocal n,best
        if r>=5:
            n+=1;h=gamma(f,r)
            if check(h):
                print("FOUND",q,w,h,flush=True);return True
            if len(h)==3:
                ratio=h[1]**2/(4*h[0]*h[2])
                if ratio<best[0]:best=(ratio,w)
        if r<maxr:
            for v in (1,q):
                if rec(cone(f,r,v),r+1,w+(v,)):return True
    rec(np.array([1],dtype=object),1,())
    print("q, checked, best quadratic discriminant ratio and profile:",q,n,best,flush=True)
for q in (2,11,101):
    scan(q,10)
```

