```python
from pathlib import Path
src = '''
from math import comb
from functools import lru_cache as cache0
import numpy as np
from itertools import product
cache=cache0(None)
@cache
def gb(n,k,q):
    if k==0 or k==n:return 1
    if k<0 or k>n:return 0
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# A component (d,n,q) is the rank-d truncation of the subspace lattice
# of dimension n over F_q. At q=1 it is a uniform matroid.
@cache
def lows(c):
    d,n,q=c
    return [(None,1)] + [((i,i,q),gb(n,i,q)) for i in range(1,d)] + [(c,1)]
@cache
def subtypes(cs):
    out={}
    for row in product(*(lows(c) for c in cs)):
        t=tuple(sorted(c for c,m in row if c))
        if t==cs: continue
        v=1
        for c,m in row:v*=m
        out[t]=out.get(t,0)+v
    return out
@cache
def sums(cs,r):
    A=[[0]*(i+1) for i in range(r)]
    for t,m in subtypes(cs).items():
        i=sum(c[0] for c in t)
        if i>=r:continue
        for j,a in enumerate(aug(t)):A[i][j]+=m*a
    return A
@cache
def aug(cs):
    if not cs:return (1,)
    r=sum(c[0] for c in cs)
    return compute(cs,r,True)
def compute(cs,r,augmented=False):
    a=[0]*(r+augmented)
    for i,A in enumerate(sums(cs,r)):
        h=r-i+augmented
        s=(-1)**(r-i+1)
        for j,x in enumerate(A):
            for k in range(h):a[j+k]+=s*x
    return tuple(a)
def gamma(a):
    d=len(a)-1;b=[]
    for i in range(d//2+1):
        b.append(a[i]-sum(b[j]*comb(d-2*j,i-j) for j in range(i)))
    return b
def score(g):
    if len(g)<3:return 1
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    # scale variable to keep largest and smallest coefficients comparable
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    roots=np.roots([x/g[0]*scale**i for i,x in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots)>1e-7:return -max(abs(x.imag)/(1e-20+abs(x)) for x in roots)
    a=sorted(-x.real for x in roots)
    return min((v-u)/(v+u) for u,v in zip(a,a[1:]))
'''
Path('searchchow.py').write_text(src)
from searchchow import *
for cs in [((3,4,1),),((5,5,2),),((3,3,2),(4,4,3))]:
    a=compute(cs,sum(c[0] for c in cs));print(cs,a,gamma(a),score(gamma(a)))
```

