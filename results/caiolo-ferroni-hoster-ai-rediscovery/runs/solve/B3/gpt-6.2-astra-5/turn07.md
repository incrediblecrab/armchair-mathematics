```python
from functools import lru_cache as memo
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np, random
random.seed(572)
@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def C(j):
    return [(-1)**i*comb(j-i,i) for i in range(j//2+1)]
def make(qs):
    @memo(None)
    def F(ds):
        return calc(ds,sum(ds),1) if any(ds) else (1,)
    def calc(ds,r,aug):
        g=[0]*((r-1+aug)//2+1)
        for js in product(*(range(d+1) for d in ds)):
            j=sum(js)
            if j>=r:continue
            f=(-1)**(r-j+1);tail=j
            for n,k,q in zip(ds,js,qs):
                tail-=k;f*=ga(n,k,q)*q**((n-k)*tail)
            for i,b in enumerate(F(js)):
                for l,c in enumerate(C(r-j-1+aug)):g[i+l]+=f*b*c
        return tuple(g)
    return calc
def score(g):
    # Balance the variable, and find roots from both ends.
    from math import log,exp
    a=np.array([log(n) for n in g])
    a-=np.linspace(a[0],a[-1],len(a))
    a=np.exp(a-max(a))
    v=np.roots(a[::-1]);w=np.roots(a)
    roots=sorted([z for z in v if abs(z)<=1]+[1/z for z in w if abs(z)<1],key=abs)
    if len(roots)!=len(g)-1 or max(abs(z.imag)/(abs(z.real)+1e-300) for z in roots)>1e-7:
        import sympy as sp
        from functools import reduce
        from math import gcd
        d=reduce(gcd,g)
        p=sp.Poly.from_list([n//d for n in reversed(g)],sp.Symbol('t')).sqf_part()
        if p.count_roots(-sp.oo,0)!=p.degree():return -1
        return float('inf')
    return min(abs(b/a) for a,b in zip(roots,roots[1:]))
best={}
for trial in range(2400):
    m=random.choice((2,3,3,4,4,5))
    ds=tuple(random.choices(range(1,7),k=m))
    if not 5<=sum(ds)<=22:continue
    q=2**random.choice((1,2,4,8,12))
    qs=tuple(random.choices([q,1],k=m-1)+[q])
    # Some inner layers are over a subfield.
    l=random.randint(0,m)
    qs=qs[:l]+tuple(min(x,2) for x in qs[l:])
    calc=make(qs)
    for r in sorted(set([sum(ds),sum(ds)-1,random.randint(5,sum(ds))])):
        if r<5:continue
        g=calc(ds,r,0);s=score(g)
        if s<best.get(r,(1e9,))[0]:best[r]=(s,ds,qs)
        if s<0:print('FOUND',r,ds,qs,g,flush=True);raise SystemExit
    if trial%400==0:print('progress',trial,flush=True)
for r,k in sorted(best.items()):print(r,k)
```
