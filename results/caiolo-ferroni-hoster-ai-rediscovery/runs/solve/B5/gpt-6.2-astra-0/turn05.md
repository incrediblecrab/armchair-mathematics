```python
from math import comb,log,exp
from itertools import product,accumulate
from functools import lru_cache
import numpy as np, random, time
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

def gamma(ds,incs,q):
    # Consecutive unconstrained blocks can be merged into the following block.
    cuts=[i for i in range(len(ds)-1) if incs[i+1]<ds[i+1]]
    # A cap at i is redundant when cap[i+1]==cap[i], or cap[i] equals
    # cap[i-1]+ds[i]. Remove only the latter, retaining the dimensions.
    kept=[i for i,(d,c) in enumerate(zip(ds,incs)) if d>c or i==len(ds)-1]
    ends=[-1]+kept
    ds=[sum(ds[a+1:b+1]) for a,b in zip(ends,ends[1:])]
    # use original cumulative cap values at kept points
    caps=[sum(incs[:i+1]) for i in kept]
    dims=list(accumulate(ds)); ids=[];fs=[];rs=[]
    for a in product(*(range(d+1) for d in ds)):
        ss=list(accumulate(a))
        excess=max([0]+[s-c for s,c in zip(ss,caps)])
        if any(s-c==excess and s!=D for s,c,D in zip(ss,caps,dims)):continue
        r=ss[-1]-excess
        tmp=[0]*(r+2)
        top=tuple(ds)==a
        h=[0]*r if top else None
        for b,t,f in zip(ids,rs,fs):
            if any(v>u for u,v in zip(a,b)):continue
            co=1;gap=0
            for u,v in zip(a,b):
                co*=Q(u,v,q)*q**(v*gap);gap+=u-v
            d=r-t;co=co if d%2 else -co
            for k,v in enumerate(f):
                w=co*v;tmp[k]+=w;tmp[k+d+1]-=w
                if top and k:h[k-1]-=w
        if not r:tmp[0]=1
        f=list(accumulate(tmp[:-1]));ids.append(a);rs.append(r);fs.append(f)
        if top:h=[u+v for u,v in zip(h,f[1:])]
    assert h==h[::-1]
    g=[]
    for i in range((len(h)+1)//2):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    return h,g

def inspect(g):
    if len(g)<3:return 0,1e99,[]
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    logs=[log(v)+i*s for i,v in enumerate(g)];a=[exp(t-max(logs)) for t in logs[::-1]]
    roots=np.roots(a); mags=sorted(log(abs(z))+s for z in roots)
    return max(abs(z.imag/z) for z in roots),min(v-u for u,v in zip(mags,mags[1:])),mags
def check(g):
    import sympy as sp
    x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
    return [(f.degree(),f.count_roots(-sp.oo,0)) for f,mul in p.sqf_list()[1]]
for q in [2,17,1009,65537]:
    h,g=gamma([5,7,7,4],[4,2,7,4],q)
    im,gap,roots=inspect(g)
    print(q,gap,[round(w/log(q),4) for w in roots],flush=True)

rng=random.Random(715);best=(100,None);start=time.monotonic();done=0
for it in range(12000):
    m=rng.choice([2,2,2,3])
    ds=[rng.randint(2,10) for _ in range(m-1)]+[rng.randint(3,14)]
    cs=[rng.randint(1,d-1) for d in ds[:-1]]+[rng.choice([ds[-1],ds[-1],rng.randint(1,ds[-1])])]
    if not 6<=sum(cs)<=24:continue
    q=rng.choice([2,3,7,101,1009,65537])
    h,g=gamma(ds,cs,q);done+=1
    im,gap,mags=inspect(g)
    if gap<best[0]:best=(gap,(ds,cs,q,im))
    if im>1e-6:
        cert=check(g)
        if any(d!=n for d,n in cert):
            print("FOUND flag geometry",ds,cs,q,"gamma",g,"certificate",cert,flush=True);break
    if time.monotonic()-start>235:break
print("tested",done,"closest",best)
```
