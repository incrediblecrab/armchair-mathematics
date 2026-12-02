```python
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, ceil, floor

# Close part of the finite-q gap below 512 for arbitrary cores. Bound
# numbers of actual flags, before the signed flag-h transformation.
@cache
def G(q,n,k):
    if not 0 <= k <= n:
        return 0
    if k==0 or k==n:
        return 1
    return G(q,n-1,k-1)+q**k*G(q,n-1,k)

weights = [[sum((-1)**((u^v).bit_count()) for u in us if v&u==v)
            for v in range(16)] for us in ((15,), (14,13,11), (10,))]

@cache
def ordinary(i,j):
    def go(s,k,l,mask,steps,w):
        if (k,l)==(i,j):
            yield mask,steps,w
        for r in range(mask.bit_length()+1,5):
            for a,b in product(range(k,i+1),range(l,j+1)):
                t=r-a-b
                if t>=s:
                    yield from go(t,a,b,mask+(1<<(r-1)),steps+(t,),
                                  w*comb(i-k,a-k)*comb(j-l,b-l))
    return list(go(0,0,0,0,(),1))

@cache
def saturated(i,j):
    def go(s,k,l,sat,mask,steps,w):
        if sat and l==j:
            yield mask,steps,w
        for t in range(s,5):
            for a,b in product(range(k,i+1),range(l,j+1)):
                for z in ((1,) if sat else (0,1)):
                    if z and (t<3 or k!=i or a!=i):
                        continue
                    r=t+b+(0 if z else a)
                    if mask.bit_length()<r<=4:
                        yield from go(t,a,b,z,mask+(1<<(r-1)),steps+(t,),
                                      w*comb(i-k,a-k)*comb(j-l,b-l))
    return list(go(0,0,0,0,0,(),1))

def overlap(i,k,I):
    return comb(I,i)*comb(i,i+k-I) if max(i,k)<=I<=i+k else 0

def test(q, near_half):
    N=(q**5-1)//(q-1)
    ns=[(q**t-1)//(q-1) for t in range(6)]
    lo,hi=((F(N//2,N),F((N+1)//2,N)) if near_half else
           (F(ceil(F(2*N,5)),N),F(floor(F(3*N,5)),N)))
    @cache
    def geometry_failure(t,i):
        # A terminal rational t-space is invalid for an unsaturated
        # color iff its intersection with that plane has dimension >2-i.
        return F(sum(G(q,3,a)*G(q,2,t-a)*q**((3-a)*(t-a))
                     for a in range(3-i,min(t,3)+1)),G(q,5,t))
    @cache
    def trace_failure(t):
        # Cantelli's inequality with the exact finite-population
        # variance bound for |core intersect a uniform t-space|.
        gap=lo*ns[t]-ns[t-1]
        if gap<=0:
            return F(1)
        var=F(ns[t]*(N-ns[t]),4*(N-1))
        return var/(var+gap**2)
    @cache
    def ordinary_interval(steps,i,j):
        s,total=0,1
        for t in steps:
            total*=G(q,5-s,t-s)
            s=t
        point=1 in steps
        # In a deficient t-space at most ns[t-1] of ns[t] points
        # are retained. The model flag's rank-one rational subspace,
        # when present, is uniform inside that t-space.
        old=sum(trace_failure(t)*(F(ns[t-1],ns[t]) if point else 1)
                for t in set(steps) if t>=2)
        ep,eq=geometry_failure(s,i),geometry_failure(s,j)
        # Terminal intersection bounds imply ALL earlier ones by nesting.
        low=max(0,(lo if point else 1)-old-ep-eq)
        high=min(hi if point else 1,1-max(ep,eq))
        return ceil(total*low),floor(total*high)
    @cache
    def sat_upper(steps):
        # No proper rational terminal subspace can contain both planes.
        v=G(q,2,steps[-1]-3)
        for a,b in zip(steps,steps[1:]):
            v*=G(q,b,a)
        return v

    bounds={}
    for i,j in product(range(3),repeat=2):
        alpha=[[0,0] for _ in range(16)]
        for mask,steps,w in ordinary(i,j):
            low,high=ordinary_interval(steps,i,j)
            alpha[mask][0]+=w*low
            alpha[mask][1]+=w*high
        for k,l in ((i,j),(j,i)):
            for mask,steps,w in saturated(k,l):
                alpha[mask][1]+=w*sat_upper(steps)
        g=[]
        for W in weights:
            low=sum(v*alpha[t][int(v<0)] for t,v in enumerate(W))
            high=sum(v*alpha[t][int(v>=0)] for t,v in enumerate(W))
            assert low<=high
            g.append((low,high))
        bounds[i,j]=g
    # Interval products also work when a gamma-coefficient lower bound
    # is negative. All computations here are integer.
    def mul(X,Y):
        vals=[x*y for x,y in product(X,Y)]
        return min(vals),max(vals)
    dm={}
    for I,J in product(range(5),repeat=2):
        v=0
        for i,j,k,l in product(range(3),repeat=4):
            w=overlap(i,k,I)*overlap(j,l,J)
            if w:
                X,Y=bounds[i,j],bounds[k,l]
                v+=w*(mul(X[1],Y[1])[0]-4*mul(X[0],Y[2])[1])
        dm[I,J]=v
    return min(dm.values()),dm[0,0],sum(v<=0 for v in dm.values())

import sympy as sp
qs=[q for q in range(2,512) if len(sp.factorint(q))==1]
for near in (False,True):
    results={q:test(q,near) for q in qs}
    failed=[q for q,(v,_,_) in results.items() if v<=0]
    largest=max(failed,default=1)
    first=next(q for q in qs if q>largest)
    print("density", "nearest half" if near else "[2/5,3/5]",
          "field sizes certified below 512:",len(qs)-len(failed),"/",len(qs),
          "not certified:",failed)
    print("first prime power beyond last failure:",first,
          "minimum D-coefficient lower bound, constant lower bound, failures:",
          results[first],flush=True)
```
