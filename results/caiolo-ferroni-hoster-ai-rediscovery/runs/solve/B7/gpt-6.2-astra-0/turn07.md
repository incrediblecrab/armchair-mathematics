```python
# q-analogues of nested matroids. On the points of a flagged vector space
# with block sizes N and flag V_i, the rank of T is
# min_i(b_i + dim(T) - dim(T intersection V_i)), including V_0=0.
# This is representable by a generic linear map over an extension field:
# the jth block of columns has generic entries up through row b_j.
from functools import lru_cache
from itertools import product
from math import comb, log, exp
import numpy as np, sympy as sp, random, time
@lru_cache(None)
def binq(n,j,q):
    if j==0 or j==n:return 1
    return binq(n-1,j-1,q)+q**j*binq(n-1,j,q)
def poly(N,B,q):
    flats=[]
    for D in product(*(range(n+1) for n in N)):
        total=sum(D);rank=total;pref=0;miss=0;flat=True
        for n,d,b in zip(N,D,B):
            pref+=d;miss+=n-d
            v=total-pref+b
            if v<=rank:rank=v;flat=not miss
        if flat:flats.append((rank,D))
    flats.sort()
    D0=tuple(0 for n in N)
    computed=[(0,D0,(1,))]
    for r,D in flats[1:]:
        diff=[0]*(r+2);h=[0]*(r+1)
        for j,E,f in computed:
            if j>=r:break
            if any(e>d for e,d in zip(E,D)):continue
            u=1;missing=pw=0
            for d,e in zip(D,E):
                u*=binq(d,e,q);pw+=e*missing;missing+=d-e
            k=r-j;u*=q**pw*(-1)**k
            for i,b in enumerate(f):
                v=u*b;diff[i]-=v;diff[i+k+1]+=v;h[i+k]+=v
        f=[];v=0
        for b in diff[:-1]:
            v+=b;f.append(v)
        computed.append((r,D,tuple(f)))
    h=[a+b for a,b in zip(h,f)]
    assert h[-1]==0 and h[:-1]==h[-2::-1] and D==N
    return h[:-1]
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(1+d//2):
        g.append(h[j]-sum(b*comb(d-2*i,j-i) for i,b in enumerate(g)))
    return g
def sign(g,t):
    a,b=t.as_integer_ratio();v=g[-1];w=b
    for c in g[-2::-1]:v=v*a+c*w;w*=b
    return (v>0)-(v<0)
def check(g):
    m=len(g)-1;logs=[log(c) for c in g];s=(logs[0]-logs[-1])/m
    v=[b+i*s for i,b in enumerate(logs)]
    roots=sorted(abs(i) for i in np.roots([exp(i-max(v)) for i in reversed(v)]))
    if not all(sign(g,-exp(s)*(a*b)**.5)==(-1)**i for i,(a,b) in enumerate(zip(roots,roots[1:]),1)):
        f=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
        if any(p.count_roots(-sp.oo,0)<p.degree() for p,e in f.sqf_list()[1]):return -1
    return min(b/a for a,b in zip(roots,roots[1:]))
rng=random.Random(92646);start=time.monotonic();seen=set();best={}
for trial in range(30000):
    r=rng.randint(5,16);length=rng.choice([2,2,3,3,4])
    cuts=[0]+sorted(rng.sample(range(1,r),length-1))+[r]
    B=tuple(cuts[1:]);N=tuple(b-a+rng.choice([0,1,1,2,3,5,8]) for a,b in zip(cuts,cuts[1:]))
    q=rng.choice([1,2,3,7,32,256])
    key=N,B,q
    if key in seen:continue
    seen.add(key);h=poly(*key);g=gamma(h);v=check(g)
    if v<best.get(r,(1e99,))[0]:best[r]=v,key
    if v<0:
        print("FOUND: block sizes, cumulative capacities, field order",key,"H=",h,"gamma=",g,flush=True);break
    if time.monotonic()-start>175:break
print("checked",len(seen),"parameters in",round(time.monotonic()-start,1),"seconds")
print(sorted(best.items()))
```
