```python
# Three dependent projective flats. Start with vector spaces V1,V2,V3
# over GF(q), each containing T, and quotient their external direct sum by
# {(t,t,t): t in T}. Take every projective point of the three images.
# This includes the union of the two axes and the diagonal in V x V.
from functools import lru_cache as memo
from itertools import product
from math import comb, log, exp
import time, random
import numpy as np
import sympy as sp

C = memo(None)

@C
def G(n,k,q):
    if not 0 <= k <= n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

@C
def common(t,q):
    # Count triples in T whose three pairwise intersections are all D.
    out=[]
    for d in range(t+1):
        m=t-d
        for a in range(m+1):
            for b in range(m-a+1):
                pairs=G(t,d,q)*G(m,a,q)*G(m-a,b,q)*q**(a*b)
                for c in range(m-max(a,b)+1):
                    w=sum(G(a,i,q)*G(b,j,q)*(-1)**(i+j)
                          *q**(comb(i,2)+comb(j,2))*G(m-i-j,c-i-j,q)
                          for i in range(min(c,a)+1) for j in range(min(c-i,b)+1))
                    if w:out.append((d,(d+a,d+b,d+c),pairs*w))
    return out

@C
def FH(V,t,q,r):
    if not r:return (1,),(1,)
    f=[0]*(r+2);h=[0]*(r+1)
    for d,A,mult in common(t,q):
        k=sum(A)-d
        if k>=r:continue
        ranges=[range(min(v-t,r-1-k)+1) for v in V]
        for E in product(*ranges):
            j=k+sum(E)
            if j>=r:continue
            u=mult*(-1)**(r-j); D=tuple(sorted(a+e for a,e in zip(A,E)))
            for v,a,e in zip(V,A,E):
                u*=G(v-t,e,q)*q**((t-a)*e)
            for i,b in enumerate(FH(D,d,q,j)[0]):
                w=u*b;h[i+r-j]+=w;f[i]-=w;f[i+r-j+1]+=w
    for i in range(1,r+1):f[i]+=f[i-1]
    h=[a+b for a,b in zip(h,f)]
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(f[:-1]),tuple(h[:-1])

def check(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(b*comb(d-2*i,j-i) for i,b in enumerate(g)))
    m=len(g)-1;logs=[log(c) for c in g];s=(logs[0]-logs[-1])/m
    v=[c+i*s for i,c in enumerate(logs)]
    roots=sorted(abs(i) for i in np.roots([exp(c-max(v)) for c in reversed(v)]))
    for j,(a,b) in enumerate(zip(roots,roots[1:]),1):
        p,q=float(-exp(s)*(a*b)**.5).as_integer_ratio();y=g[-1];w=q
        for c in g[-2::-1]:y=y*p+c*w;w*=q
        if (-1)**j*y<=0:
            f=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
            if any(z.count_roots(-sp.oo,0)<z.degree() for z,e in f.sqf_list()[1]):
                return -1,g
            break
    return min(b/a for a,b in zip(roots,roots[1:])),g

assert FH((1,1,1),1,2,2)[1]==(2,2)
rng=random.Random(995423);seen=set();best={};start=time.monotonic()
for trial in range(8000):
    t=rng.randint(1,8)
    V=tuple(sorted(t+rng.randint(0,4) for _ in range(3)))
    r0=sum(V)-t
    if r0<5:continue
    r=rng.randint(max(5,r0-6),r0);q=rng.choice([2,3,7,32,256])
    key=V,t,q,r
    if key in seen:continue
    seen.add(key);h=FH(*key)[1];z,g=check(h)
    if z<best.get(r,(1e99,))[0]:best[r]=z,key
    if z<0:
        print("FOUND: petal dimensions, relation dimension, field, truncation:",key)
        print("H",h,"gamma",g,flush=True);break
    if time.monotonic()-start>160:break
print("exactly tested",len(seen),"parameter tuples in",round(time.monotonic()-start,1),"seconds")
print("smallest gamma-root ratios by rank:",sorted((r,round(v[0],5)) for r,v in best.items()))
```
