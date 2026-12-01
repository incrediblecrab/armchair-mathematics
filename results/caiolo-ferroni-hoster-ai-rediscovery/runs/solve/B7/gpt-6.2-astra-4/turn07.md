```python
from functools import lru_cache as lc
from math import comb
from itertools import product,combinations_with_replacement
from collections import Counter
import sympy as sp,time
cache=lc(None)
# Record a tower by ((q_1,keep_apex_1),...). The bottom is a point.
@cache
def flats(z,k):
    n=len(z)+1
    if k==0:return {None:1}
    if not z:return {():1} if k==1 else {}
    if k<0 or k>n:return {}
    q,v=z[-1];u=z[:-1]
    a=Counter({t:m*q**k for t,m in flats(u,k).items()})
    if k>1:
        for t,m in flats(u,k-1).items():a[t+((q,v),)]+=m
    elif v:a[()]+=1
    return a
@cache
def fh(z):
    if z is None:return (1,),(1,)
    n=len(z)+1;f=[0]*(n+1);h=[0]*n
    for j in range(n):
        dif=n-j;w=(-1)**(dif-1)
        for t,m in flats(z,j).items():
            for i,c in enumerate(fh(t)[0]):
                v=w*m*c
                for l in range(dif):
                    h[i+l]+=v;f[i+l]+=v
                f[i+dif]+=v
    return f,h
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(c*comb(d-2*i,j-i) for i,c in enumerate(g)))
    return g
def check(g):
    if len(g)==3:return g[1]**2-4*g[0]*g[2]
    d,c,b,a=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
def run():
    start=time.time();best=(1,None);n=0
    for r in [5,6,7,8]:
        for powers in combinations_with_replacement([1,2,4,8,16],r-1):
            # Divisibility ensures that each new field contains the preceding one.
            for vs in product([True,False],repeat=r-1):
                if powers[0]==1 and not vs[0]:continue
                z=tuple(zip([2**m for m in powers],vs))
                h=fh(z)[1];g=gamma(h);det=check(g);n+=1
                if det<0:print("FOUND",z,h,g);return
                val=det/(g[1]**2 if len(g)==3 else g[1]**2*g[2]**2)
                if val<best[0]:best=val,(z,g)
            if time.time()-start>160:print("partial",n,best);return
        print("rank",r,"checked cumulative",n,"best",best,flush=True)
run()
```

