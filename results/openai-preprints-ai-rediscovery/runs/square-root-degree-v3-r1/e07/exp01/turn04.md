```python
# Dimension-free relaxation: draw the coordinate columns of three cube points
# iid from a rational law on {0,1}^3. If two rows have sign means a,b and
# product mean t, E[chi_S(x)chi_T(y)] = a^(k-r)b^(l-r)t^r, exactly for ANY n.
# PSD tests: the (k,l) Gram entry of the vectors indexed by |I|=j,
# U_{j,k}(I)=sum_{|S|=k,S>=I} fhat(S), uses binom(r,j) per ordered pair.
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from itertools import product,combinations
from math import comb,gcd
from functools import reduce

d=3
O=[(k,l,r) for l in range(d+1) for k in range(l+1) if (k+l)%2==0 for r in range(k+1)]
obj=np.array([int(k==l==1) for k,l,r in O])
E=np.array([[int(k+l-2*r==2*i) for k,l,r in O] for i in range(d+1)])
e=[1]+[0]*d
# y sums both orientations when k!=l. Simultaneous global negation is averaged out.
print("orbit order",O)
rows=[]; bs=[]; names=[]
def add(row,b,name):
    g=reduce(gcd,(abs(int(x)) for x in [*row,b])) or 1
    rows.append([int(x)//g for x in row]); bs.append(int(b)//g); names.append(name)
for j in range(d+1):
    for par in (0,1):
        lev=[k for k in range(j,d+1) if k%2==par]
        if not lev: continue
        vec=[(1,)] if len(lev)==1 else [(u,v) for u in range(9) for v in range(-8,9)
                  if gcd(u,abs(v))==1 and (u>0 or v>0)]
        for q in vec:
            Q=dict(zip(lev,q))
            add([-comb(r,j)*Q.get(k,0)*Q.get(l,0) for k,l,r in O],0,("PSD",j,lev,q))
def comps(n,k):
    if k==1: yield (n,);return
    for i in range(n+1):
        for v in comps(n-i,k-1): yield (i,)+v

bits=np.array(list(product((0,1),repeat=3)))
pairs=list(combinations(range(3),2))
feat=np.array([*(1-2*bits).T,*[(1-2*(bits[:,i]^bits[:,j])) for i,j in pairs]])
sgs=[(1,1,1),(-1,-1,1),(-1,1,-1),(1,-1,-1)]
pool=[]
def law_pool(m):
    C=np.array(list(comps(m,8)))
    v=C@feat.T
    fs=[]
    for h,(i,j) in enumerate(pairs):
        a,b,t=v[:,i],v[:,j],v[:,3+h]
        fs.append(np.stack([(a**(k-r)*b**(l-r)+b**(k-r)*a**(l-r))*t**r*m**(2*d-k-l+r)
                            for k,l,r in O],axis=1))
    den=2*m**(2*d)
    for sg in sgs:
        R=-sum(s*M for s,M in zip(sg,fs))
        R,ix=np.unique(R,axis=0,return_index=True)
        pool.append((R,den,sg,C[ix]))

def solve():
    A=np.array(rows); b=np.array(bs)
    scale=np.maximum(1,np.maximum(np.abs(A).max(axis=1),abs(b)))
    lp=linprog(-obj,A_ub=A/scale[:,None],b_ub=b/scale,A_eq=E,b_eq=e,
               bounds=(None,None),method="highs")
    assert lp.success,lp.message
    return lp
def certificate(lp):
    iu=np.flatnonzero(-lp.ineqlin.marginals>1e-8)
    ie=np.flatnonzero(abs(lp.eqlin.marginals)>1e-8)
    M=sp.Matrix([rows[i] for i in iu]+[list(map(int,E[i])) for i in ie])
    sol=sp.linsolve((M.T,sp.Matrix(obj.tolist())))
    z=next(iter(sol)); assert not any(v.free_symbols for v in z)
    assert all(v>=0 for v in z[:len(iu)])
    val=sum(v*b for v,b in zip(z,[bs[i] for i in iu]+[e[i] for i in ie]))
    print("exact upper",val,"dual terms (row normalized by gcd):",flush=True)
    for i,v in zip(iu,z):print(v,names[i],flush=True)
    print("equality multipliers",list(zip(ie,z[len(iu):])),flush=True)

for m in (1,2,3,4,5,6,8,10,12):
    law_pool(m)
    for it in range(120):
        lp=solve()
        new=[]
        for R,den,sg,C in pool:
            err=R@lp.x/den-1
            i=err.argmax()
            if err[i]>1e-9: new.append((R[i],den,("triangle",tuple(C[i]),sg)))
        if not new: break
        for line in new:add(*line)
    print("iid denominators through",m,"dimension-free cubic upper",-lp.fun,flush=True)
    if -lp.fun<3-1e-8:
        certificate(lp);break
```
