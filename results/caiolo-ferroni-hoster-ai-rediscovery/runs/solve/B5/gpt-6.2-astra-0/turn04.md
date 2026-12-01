```python
from math import comb, log, exp
from functools import lru_cache
from itertools import product,accumulate
import numpy as np, random, time

@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

def finish(r,z):
    fs=[]
    for i,t in enumerate(r):
        if not t:fs.append([1]);continue
        a=[0]*(t+2)
        for j,c in z[i]:
            d=t-r[j]; c=c if d%2 else -c
            for k,v in enumerate(fs[j]):
                w=c*v;a[k]+=w;a[k+d+1]-=w
        fs.append(list(accumulate(a[:-1])))
    h=fs[-1][1:].copy()
    for j,c in z[-1]:
        if (r[-1]-r[j])%2:c=-c
        for k,v in enumerate(fs[j][1:]):h[k]+=c*v
    assert h==h[::-1]
    g=[]
    for k in range((len(h)+1)//2):
        g.append(h[k]-sum(v*comb(len(h)-1-2*j,k-j) for j,v in enumerate(g)))
    return h,g

# The flag blocks have dimensions ds; caps are imposed on their cumulative sums.
# q=1 uses subsets of a partitioned ground set. For q>1 use F_q-subspaces.
def flagmat(ds,caps,q):
    dims=list(accumulate(ds)); ids=[];rs=[];rows=[]
    for a in product(*(range(d+1) for d in ds)):
        ss=list(accumulate(a))
        excess=max([0]+[s-c for s,c in zip(ss,caps)])
        if any(s-c==excess and s!=D for s,c,D in zip(ss,caps,dims)):continue
        row=[]
        for j,b in enumerate(ids):
            if all(v<=u for u,v in zip(a,b)):
                coef=1;gap=0
                for u,v in zip(a,b):
                    coef*=Q(u,v,q)*q**(v*gap)
                    gap+=u-v
                row.append((j,coef))
        ids.append(a);rs.append(ss[-1]-excess);rows.append(row)
    return finish(rs,rows)

def screen(g):
    if len(g)<3:return 0,1e99
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    a=[log(v)+i*s for i,v in enumerate(g)];a=[exp(t-max(a)) for t in a[::-1]]
    roots=np.roots(a);logs=sorted(log(abs(z)) for z in roots)
    return max(abs(z.imag/z) for z in roots),min(v-u for u,v in zip(logs,logs[1:]))
print("rank-3 uniform, PG(3,2):",flagmat([4],[3],1),flagmat([4],[4],2),flush=True)
rng=random.Random(714);best=(100,None); start=time.monotonic();done=0
for it in range(1100):
    m=rng.choice([2,2,3,3,4])
    ds=[rng.randint(2,7) for _ in range(m)]
    caps=list(accumulate([rng.randint(1,d) for d in ds]))
    if not 5<=caps[-1]<=18:continue
    q=rng.choice([1,1,2,3,7,31,1009,65537])
    h,g=flagmat(ds,caps,q);done+=1
    im,gap=screen(g)
    if gap<best[0]:best=(gap,(ds,caps,q))
    if im>1e-6:
        import sympy as sp
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
        if any(f.degree()!=f.count_roots(-sp.oo,0) for f,mul in p.sqf_list()[1]):
            print("FOUND",ds,caps,q,h,g,flush=True);break
    if time.monotonic()-start>210:break
print("tested",done,"closest",best)
```


