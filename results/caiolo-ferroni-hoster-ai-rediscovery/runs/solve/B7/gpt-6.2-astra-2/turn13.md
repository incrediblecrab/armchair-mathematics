```python
# Test free lifts (elongations) of partition matroids, followed by arbitrary
# truncations. These need not be paving: different blocks can retain short
# circuits of different sizes. For base rank function r0, the lift by e
# has rank min(|X|,r0(X)+e). When |X|-r0(X)<e, X is automatically a flat
# with Boolean lower interval; otherwise X is a flat iff it was a base flat.
import math, random, time
from itertools import product
from functools import lru_cache as memo
from collections import Counter
import numpy as np

@memo(None)
def fib(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
def inc(h,p,f,n):
    for j,y in enumerate(f):
        for i,x in enumerate(p):h[i+j]+=n*y*x
@memo(None)
def boo(r):
    if r<2:return (1,)
    h=[0]*(r//2+1)
    for k in range(r):inc(h,boo(k),fib(r-k),(-1)**(r-k+1)*math.comb(r,k))
    return tuple(h)

# Type (b, blocks): b coloops; each block is a non-free U(c,n).
@memo(None)
def data(e,b,blocks,cap):
    r0=b+sum(c for c,n in blocks);N=b+sum(n for c,n in blocks)
    r=min(N,r0+e)
    cap=min(cap,r)
    sums=[[0]*(k//2+1) for k in range(cap)]
    # Count low-nullity subsets of each small cardinality by convolution.
    ways=Counter({(j,0):math.comb(b,j) for j in range(min(b+1,cap))})
    if e:
        for c,n in blocks:
            ans=Counter()
            for (j,f),v in ways.items():
                for i in range(min(n+1,cap-j,c+e-f)):
                    ans[i+j,f+max(0,i-c)]+=v*math.comb(n,i)
            ways=ans
        for (k,_),mult in ways.items():
            for j,x in enumerate(boo(k)):sums[k][j]+=mult*x
    # High-nullity flats have a completely filled subset of blocks;
    # all remaining selected elements are coloops in the restriction.
    for mask in range(1<<len(blocks)):
        whole=tuple(bl for i,bl in enumerate(blocks) if mask>>i&1)
        if sum(n-c for c,n in whole)<e:continue
        d=e+sum(c for c,n in whole)
        if d>=cap:continue
        t=[math.comb(b,j) for j in range(min(b+1,cap-d))]
        for i,(c,n) in enumerate(blocks):
            if mask>>i&1:continue
            u=[0]*min(len(t)+c-1,cap-d)
            for k,v in enumerate(t):
                for j in range(min(c,len(u)-k)):
                    u[k+j]+=v*math.comb(n,j)
            t=u
        for a,v in enumerate(t):
            k=a+d
            if not whole or sum(n-c for c,n in whole)==e: f=boo(k)
            else:f=calc(e,a,whole,k,True)
            for j,x in enumerate(f):sums[k][j]+=v*x
    return sums
@memo(None)
def calc(e,b,blocks,r,aug):
    if r<2:return (1,)
    h=[0]*((r if aug else r-1)//2+1)
    for k,p in enumerate(data(e,b,blocks,r)):
        inc(h,p,fib(r-k if aug else r-k-1),(-1)**(r-k+1))
    return tuple(h)
def bad(h):
    if len(h)<3:return False
    if len(h)==3:return h[1]*h[1]<4*h[0]*h[2]
    s=(math.log(h[0])-math.log(h[-1]))/(len(h)-1)
    lg=[math.log(c)+i*s for i,c in enumerate(h)]
    roots=np.roots([math.exp(y-max(lg)) for y in reversed(lg)])
    if any(abs(x.imag)>1e-7*max(1e-50,abs(x)) for x in roots):
        import sympy as sp
        p=sp.Poly.from_list(list(reversed(h)),sp.Symbol('t')).sqf_part()
        return p.count_roots()<p.degree()
    return False
assert calc(0,0,((3,4),),3,False)==(3,5)
assert calc(2,0,((1,4),),3,False)==(3,5)
random.seed(91388);t0=time.monotonic();tested=0;best=(1e3,None)
for it in range(1400):
    m=random.randint(2,5)
    cs=[random.randint(1,7) for _ in range(m)]
    blocks=tuple(sorted((c,c+random.choice([1,2,3,7,30,1001,10**6])) for c in cs))
    b=random.randint(0,4)
    e=random.randint(0,min(sum(n-c for c,n in blocks),7))
    R=b+sum(cs)+e
    for r in sorted(set([min(R,17),random.randint(min(R,5),min(R,15))])):
        h=calc(e,b,blocks,r,False);tested+=1
        if bad(h):print("FOUND",e,b,blocks,r,h,flush=True);quit()
        for i in range(1,len(h)-1):
            v=h[i]**2/(h[i-1]*h[i+1])*i*(len(h)-i-1)/((i+1)*(len(h)-i))
            if v<best[0]:best=v,(e,b,blocks,r,i)
    calc.cache_clear();data.cache_clear()
    if time.monotonic()-t0>235:break
print("tested",tested,"best normalized ratio",best)
```
