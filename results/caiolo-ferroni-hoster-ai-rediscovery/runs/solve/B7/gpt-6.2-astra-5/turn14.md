```python
# Restrict PG(n-1,q) to selected layers V_i \ V_{i-1} of a complete flag.
# A j-subspace with pivot set I occurs q^sum(I_l-l) times. Its induced
# pattern is the subword on I, and it is spanned iff its last pivot is kept.
from functools import lru_cache
from math import comb
from itertools import accumulate
from collections import Counter
import numpy as np, sympy as sp, random, time

@lru_cache(None)
def flats(w,q,j):
    if not j:return {():1}
    if j>len(w):return {}
    z=Counter(flats(w[:-1],q,j))
    weight=q**(len(w)-j)
    for u,n in flats(w[:-1],q,j-1).items():z[u+(w[-1],)]+=weight*n
    return z
@lru_cache(None)
def fh(w,q,r):
    if not r:return (1,),(1,)
    dif=[0]*(r+2);rem=[0]*(r+1)
    for j in range(r):
        z=r-j
        for u,n in flats(w,q,j).items():
            if j and not u[-1]:continue
            s=(-1)**(z+1)*n
            for i,a in enumerate(fh(u,q,j)[0]):
                v=s*a;dif[i]+=v;dif[i+z+1]-=v;rem[i+z]-=v
    f=tuple(accumulate(dif[:-1]));h=tuple(x+y for x,y in zip(f,rem))[:-1]
    assert h==h[::-1]
    return f,h
def check(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    D=len(g)-1;a=[v*g[0]**i*g[1]**(D-i) for i,v in enumerate(g)]
    roots=np.roots([b/max(a) for b in a[::-1]])
    if all(z.imag==0 and z.real<0 for z in roots):
        z=sorted(float(-v.real) for v in roots)
        for i,(l,r) in enumerate(zip(z,z[1:]),1):
            p,q=((l+r)/2).as_integer_ratio();v=a[-1];den=1
            for b in a[-2::-1]:den*=q;v=b*den-p*v
            if (-1)**i*v<=0:break
        else:return True,g
    p=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in p.sqf_list()[1]),g
start=time.monotonic();ct=0
for n in range(5,14):
    for q in (2,7,251):
        for i in range(2**(n-1)):
            w=tuple((i>>j)&1 for j in range(n-1))+(1,)
            for r in {n,max(n-2,5)}:
                h=fh(w,q,r)[1];ok,g=check(h);ct+=1
                if not ok:
                    print("EXACT FAILURE: w,q,r",w,q,r,"H",h,"gamma",g);raise SystemExit
        if time.monotonic()-start>100:break
        flats.cache_clear();fh.cache_clear()
    if time.monotonic()-start>100:break
print("checked",ct,"projective flag-layer restrictions and truncations")
```
