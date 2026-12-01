```python
from math import comb
from fractions import Fraction
from functools import cache
import numpy as np
@cache
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def uni(r,n):
    return [(j,{i:comb(n if j==r else j,i) for i in range(j)}) for j in range(r+1)]
def glue(c,sides,q,aff=False,cut=None):
    from itertools import product
    # union of projective spaces with a common rank-c core, independent projection summands
    # flats described by dimension in core and dimension in each projection
    r=c+sum(sides)
    if cut is None:cut=r
    top=(c,)+tuple(sides)
    T=sorted((a for a in product(*(range(v+1) for v in top)) if sum(a)<cut and (not aff or not a[0] or sum(a[1:]))),key=sum)+[top]
    A=[]
    for i,a in enumerate(T):
        z={}
        for j,b in enumerate(T[:i]):
            if any(u<v for u,v in zip(a,b)):continue
            val=gb(a[0],b[0],q)*q**((a[0]-b[0])*sum(b[1:]))
            for u,v in zip(a[1:],b[1:]):val*=gb(u,v,q)
            z[j]=val
        A.append((sum(a) if a!=top else cut,z))
    return A
def cone(A,q,aff=False,cut=None):
    r=A[-1][0]+1
    if cut is None:cut=r
    T=sorted(((i,k) for i,(j,_) in enumerate(A) for k in (0,1) if j+k<cut and not(aff and i==0 and k)),key=lambda t:A[t[0]][0]+t[1])+[(len(A)-1,1)]
    ids={t:k for k,t in enumerate(T)}
    B=[]
    for u,(i,k) in enumerate(T):
        z={ids[j,l]:n*q**((k-l)*A[j][0]) for j,n in (A[i][1]|{i:1}).items() for l in range(k+1) if (j,l) in ids and ids[j,l]<u}
        B.append((min(cut,A[i][0]+k),z))
    return B
def gamma(A):
    B=[]; H=[]
    for i,(r,z) in enumerate(A):
        m={i:1}
        for j,n in z.items():
            for a,b in B[j].items():m[a]=m.get(a,0)-n*b
        B.append(m)
        if not r:H.append([1]);continue
        h=[abs(m[0])]+[0]*(r-1)
        for j,b in m.items():
            d=r-A[j][0]
            if d<2:continue
            for k,c in enumerate(H[j]):
                for e in range(1,d):h[k+e]+=abs(b)*c
        H.append(h)
    assert h==h[::-1]
    d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
def margin(g):
    a=[float(Fraction(c*g[0]**(i-1),g[1]**i)) if i else 1 for i,c in enumerate(g)]
    roots=sorted(np.roots(a[::-1]),key=lambda v:v.real)
    if max(abs(x.imag/x.real) for x in roots)>1e-6:return -float(max(abs(x.imag/x.real) for x in roots))
    return float(min(abs((x-y)/(x+y)) for x,y in zip(roots,roots[1:])))
best={}
for c in (1,2,3,5,8):
 for s in ((1,1),(3,1),(2,2),(4,3),(1,1,1,1,1),(2,2,1)):
  for d in {c+sum(s),c+sum(s)-1,5,7}:
   if not 5<=d<=c+sum(s):continue
   for q in (2,16,2**20):
    for aff in (False,True):
     k=(c,s,q,aff,d)
     g=gamma(glue(c,s,q,aff,d));z=margin(g)
     if z<0:print("candidate",k,g);raise SystemExit
     if z<best.get(d,(1,))[0]:best[d]=z,k
print('glue',best)
import random
rng=random.Random(878)
best={}
for rep in range(900):
 r=rng.randint(2,7); n=rng.choice([r,r+5,16,128]);A=uni(r,n);pars=[]
 for t in range(rng.randint(max(2,5-r),6)):
    q=2**rng.choice([1,2,4,8,16,32,64]);aff=rng.choice([0,1]);d=rng.choice([r,r+1,r+1,r+1]);pars.append((q,aff,d));A=cone(A,q,aff,d);r=d
 if r<5:continue
 g=gamma(A);z=margin(g)
 if z<0:print('raw candidate (check representability with nested fields)',n,pars,g);break
 if z<best.get(r,(1,))[0]:best[r]=z,(n,pars)
else: print('cone',{r:round(v[0],7) for r,v in best.items()})
```
