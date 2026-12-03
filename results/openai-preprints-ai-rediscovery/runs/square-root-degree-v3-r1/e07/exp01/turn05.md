```python
# Face-plus-point odd cuts, without an n cutoff. For a uniformly located q-face
# let D be the alternating sum on its 2^q vertices. For a sign function D is an
# even integer, so D^2 >= +/- 2 D f(z). Multiply by binom(n,q) before averaging.
# On the remaining coordinates (x,z) have iid sign pairs of means a,b,ab-moment t.
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
from itertools import product
from math import comb,gcd
from functools import reduce
from scipy.optimize import linprog
import sympy as sp

d=3
O=[(k,l,r) for l in range(d+1) for k in range(l+1) if (k+l)%2==0 for r in range(k+1)]
obj=np.array([int(k==l==1) for k,l,r in O])
E=np.array([[int(k+l-2*r==2*i) for k,l,r in O] for i in range(d+1)])
e=[1]+[0]*d
rows=[]; bs=[]; names=[]
def add(row,b,name):
    g=reduce(gcd,(abs(int(x)) for x in [*row,b])) or 1
    rows.append([int(x)//g for x in row]); bs.append(int(b)//g); names.append(name)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
for j in range(d+1):
    for par in (0,1):
        lev=[k for k in range(j,d+1) if k%2==par]
        if not lev: continue
        vec=[(1,)] if len(lev)==1 else [(u,v) for u in range(13) for v in range(-12,13)
                  if gcd(u,abs(v))==1 and (u>0 or v>0)]
        for vec0 in vec:
            Q=dict(zip(lev,vec0))
            add([-C(r,j)*Q.get(k,0)*Q.get(l,0) for k,l,r in O],0,("PSD",j,lev,vec0))
def layers(m):
    return [(u,v,w,m-u-v-w) for u in range(m+1) for v in range(m-u+1)
            for w in range(m-u-v+1)]
def gen(q,m):
    L=np.array(layers(m))
    a,b,t=L@np.array([1,1,-1,-1]),L@np.array([1,-1,1,-1]),L@np.array([1,-1,-1,1])
    # z on the face has p negative fixed signs. For h common indices, sum over
    # their possible intersection with these p negatives (hypergeometric law).
    fact=__import__('math').factorial(q)
    pool=[]
    for p in range(q+1):
        def cross(k,l,r):
            v=0*a
            for h in range(q+1):
                ch=C(r,h)*C(k-r,q-h)
                if ch:
                    signsum=sum((-1)**i*C(p,i)*C(q-p,h-i) for i in range(h+1))
                    u,vv,w=k-r-q+h,l-r,r-h
                    v=v+(fact//C(q,h))*signsum*ch*a**u*b**vv*t**w*m**(2*d-u-vv-w)
            return v
        R=np.stack([cross(k,l,r)+cross(l,k,r) for k,l,r in O],axis=1)
        H=np.stack([2**q*fact*C(r,q)*a**(k+l-2*r)*m**(2*d-k-l+2*r) for k,l,r in O],axis=1)
        for s in (-1,1):
            V=s*R-H
            V,ix=np.unique(V,axis=0,return_index=True)
            pool.append((V,("face",q,p,s,m),L[ix]))
    return pool
def solve():
    A=np.array(rows); b=np.array(bs)
    scale=np.maximum(1,np.maximum(np.abs(A).max(axis=1),abs(b)))
    return linprog(-obj,A_ub=A/scale[:,None],b_ub=b/scale,A_eq=E,b_eq=e,
                   bounds=(None,None),method="highs")
def cert(lp):
    iu=np.flatnonzero(-lp.ineqlin.marginals>1e-8)
    ie=np.flatnonzero(abs(lp.eqlin.marginals)>1e-8)
    M=sp.Matrix([rows[i] for i in iu]+[list(map(int,E[i])) for i in ie])
    sol=next(iter(sp.linsolve((M.T,sp.Matrix(obj.tolist())))))
    assert not any(v.free_symbols for v in sol) and min(sol[:len(iu)],default=0)>=0
    val=sum(v*b for v,b in zip(sol,[bs[i] for i in iu]+[e[i] for i in ie]))
    print("rational dual value",val,flush=True)
    for i,v in zip(iu,sol):print(v,names[i],"row",rows[i],flush=True)
    print("equalities",list(zip(ie,sol[len(iu):])),flush=True)
pool=[]
for q in range(1,4):
    pool+=sum((gen(q,m) for m in (1,2,3,4,5,8,12,16,24)),[])
    for it in range(200):
        lp=solve()
        assert lp.success,lp.message
        worst=0
        for R,lab,L in pool:
            sc=np.maximum(1,np.abs(R).max(axis=1))
            viol=(R@lp.x)/sc
            i=viol.argmax()
            if viol[i]>1e-9:
                add(R[i],0,(lab,tuple(L[i])))
                worst=max(worst,viol[i])
        if not worst: break
    print("face orders through",q,"dimension-free upper",-lp.fun,"iterations",it+1,flush=True)
    if -lp.fun<3+1e-8:
        cert(lp)
        break
```
