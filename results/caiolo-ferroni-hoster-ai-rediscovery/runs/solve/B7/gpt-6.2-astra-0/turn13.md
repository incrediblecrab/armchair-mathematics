```python
# Glue two projective geometries along a subfield geometry. In GF(q)^{a+b-k}
# take the GF(p)-rational points of the first a coordinate directions and
# all GF(q)-points of the last b directions, with k shared directions (p|q as fields).
from functools import lru_cache as memo
from math import comb, log, exp
import numpy as np, sympy as sp, random, time
C=memo(None)
@C
def G(n,j,q):
    if j<0 or j>n:return 0
    if j in (0,n):return 1
    return G(n-1,j-1,q)+q**j*G(n-1,j,q)
@C
def shadow(b,k,j,l,p,q):
    return sum(G(k-j,h-j,p)*(-1)**(h-j)*p**comb(h-j,2)*G(b-h,l-h,q) for h in range(j,min(k,l)+1))
@C
def FH(a,b,k,p,q,r):
    if r==0:return (1,),(1,)
    f=[0]*(r+2);h=[0]*(r+1)
    for j in range(k+1):
        for l in range(j,min(r,b+1)):
            u=G(k,j,p)*shadow(b,k,j,l,p,q)
            if not u:continue
            for e in range(min(r-l,a-k+1)):
                d=r-e-l;n=u*G(a-k,e,p)*p**((k-j)*e)*(-1)**d
                v=FH(j+e,l,j,p,q,e+l)[0]
                for i,c in enumerate(v):
                    w=n*c;f[i]-=w;f[i+d+1]+=w;h[i+d]+=w
    for i in range(1,r+1):f[i]+=f[i-1]
    h=[v+w for v,w in zip(f,h)]
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(f[:-1]),tuple(h[:-1])
def check(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(c*comb(d-2*i,j-i) for i,c in enumerate(g)))
    v=[log(c) for c in g];s=(v[0]-v[-1])/(len(v)-1);v=[c+i*s for i,c in enumerate(v)]
    z=sorted(abs(i) for i in np.roots([exp(c-max(v)) for c in reversed(v)]))
    for j,(a,b) in enumerate(zip(z,z[1:]),1):
        p,q=(-exp(s)*(a*b)**.5).as_integer_ratio();y=g[-1];w=q
        for c in g[-2::-1]:y=y*p+c*w;w*=q
        if (-1)**j*y<=0:
            t=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
            if any(f.count_roots(-sp.oo,0)<f.degree() for f,e in t.sqf_list()[1]):return -1,g
            break
    return min(b/a for a,b in zip(z,z[1:])),g
rng=random.Random(93871);seen=set();best={};start=time.monotonic()
for t in range(16000):
    r=rng.randint(5,20);k=rng.randint(1,r-2);a=rng.randint(k+1,r-1);b=r+k-a
    p=rng.choice([2,3,7,32,127]);q=p**rng.choice([2,3,4,6,8])
    s=rng.randint(max(5,r-5),r);key=a,b,k,p,q,s
    if key in seen:continue
    seen.add(key);h=FH(*key)[1];z,g=check(h)
    if z<best.get(s,(1e99,))[0]:best[s]=z,key
    if z<0:
        print("FOUND",key,"H=",h,"gamma=",g,flush=True);break
    if time.monotonic()-start>160:break
print("exact sign or Sturm tests:",len(seen),"parameters in",round(time.monotonic()-start,1),"seconds")
print(sorted(best.items()))
```
