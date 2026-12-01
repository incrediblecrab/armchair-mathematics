```python
import os, tempfile, pathlib
p = pathlib.Path(tempfile.mkdtemp(prefix="dualchow_"))
print(p)
(p/"dc.py").write_text(r'''
import numpy as np
from math import comb
from fractions import Fraction
import sympy as sp
from itertools import product
x = sp.Symbol('x')
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def qC(n,k,q):
    if not 0<=k<=n: return 0
    a=b=1
    for i in range(min(k,n-k)):
        a*=q**(n-i)-1
        b*=q**(i+1)-1
    return a//b
# inc[j,i] counts flats of type i below any given flat of type j.
def geom(r,q=1):
    return list(range(r+1)), np.array([[(C(j,i) if q==1 else qC(j,i,q)) for i in range(r+1)] for j in range(r+1)],dtype=object)
def uniform(r,n):
    rk,z=geom(r); z[-1,:-1]=[C(n,i) for i in range(r)]
    return rk,z
def trunc(m,r):
    rk,z=m
    ids=[i for i,k in enumerate(rk) if k<r]+[len(rk)-1]
    return [rk[i] for i in ids[:-1]]+[r],z[np.ix_(ids,ids)]
def prod(a,b):
    return [i+j for i in a[0] for j in b[0]],np.kron(a[1],b[1])
def cone(m,q):
    rk,z=m
    return rk+[i+1 for i in rk],np.block([[z,0*z],[z*np.array([q**i for i in rk],dtype=object),z]])
def gamma(h):
    h=h.copy()
    d=len(h)-1; g=[]
    for j in range(d//2+1):
        a=h[j];g.append(a)
        for k in range(d-2*j+1):h[j+k]-=a*C(d-2*j,k)
    assert not any(h), h
    return g
def geth(m,full=False):
    rk,z=m
    mu=np.eye(len(rk),dtype=object)
    hs=[[1]]
    for j in range(1,len(rk)):
        idx=[i for i in range(j) if z[j,i]]
        mu[j,:j]=-z[j,idx]@mu[idx,:j]
        h=[(-1)**rk[j]*int(mu[j,0])]+[0]*(rk[j]-1)
        for i in idx:
            k=rk[j]-rk[i]; a=(-1)**k*int(mu[j,i])
            assert a>=0
            if a and k>=2:
                for l,v in enumerate(hs[i]):
                    for t in range(1,k):h[t+l]+=v*a
        hs.append(h)
    return hs if full else hs[-1]
def real(g):
    g=g[:]
    while g and not g[-1]:g.pop()
    if len(g)<=2:return True
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    # Fast filter. If ambiguous, use exact square-free Sturm count.
    log=np.log
    import math
    lg=[math.log(c) if c else float('-inf') for c in g]; sc=(lg[0]-lg[-1])/(len(g)-1)
    v=[s+i*sc-lg[0] for i,s in enumerate(lg)]
    roots=np.roots(np.exp(np.array(v[::-1])-max(v)))
    if all(abs(t.imag)<1e-10*max(1e-300,abs(t.real)) and t.real<0 for t in roots):return True
    f=sp.Poly.from_list(list(reversed(g)),x).sqf_part()
    return f.count_roots(-sp.oo,0)==f.degree()
''')
import sys
sys.path.insert(0,str(p))
from dc import *
for m in [uniform(3,4),geom(6,3),trunc(prod(geom(4,4),geom(4,4)),6),cone(uniform(5,6),3)]:
    h=geth(m);print(h,gamma(h),real(gamma(h)))
```
