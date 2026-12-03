```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import numpy as np
import sympy as sp
from itertools import product,combinations_with_replacement
from functools import reduce
from math import gcd,comb
from scipy.optimize import linprog

n=7
S=[s for s in range(1<<n) if s.bit_count()<=3]
def orb(s,t):
    return (*sorted((s.bit_count(),t.bit_count())),(s&t).bit_count())
O=sorted({orb(s,t) for s in S for t in S if (s.bit_count()+t.bit_count())%2==0})
p=len(O)
oi={o:i for i,o in enumerate(O)}
idx=np.array([[oi.get(orb(s,t),p) for t in S] for s in S])
def collect(x,y):
    return np.bincount(idx.ravel(),weights=np.outer(x,y).ravel(),minlength=p+1)[:p].astype(int)
def w(x):
    return np.array([(-1)**((x&s).bit_count()) for s in S])
obj=collect([s.bit_count()==1 for s in S],[s.bit_count()==1 for s in S])
# Known attainable primal with value 9/4: uniform embedded Maj3. Only
# inequalities exactly tight here can occur with positive dual coefficient.
trip=[s for s in S if s.bit_count()==3]
V=np.array([[1 if s.bit_count()==1 and s&u else -int(s==u) for s in S] for u in trip])
B=V.T@V
y=np.array([B[np.where(idx==i)][0] for i in range(p)])
den=4*len(trip)
assert 4*(obj@y)==9*den
F={}
for x in range(1<<n):
    for z in range(x+1):
        key=orb(x,z)
        if key not in F: F[key]=collect(w(x),w(z))
E=np.array([F[a,a,a] for a in range(n//2+1)])
assert np.all(E@y==den)
rows={}
def put(a,b,label):
    if a@y!=b*den: return
    v=tuple(map(int,[*a,b]))
    g=reduce(gcd,map(abs,v)) or 1
    v=tuple(z//g for z in v)
    if any(v): rows.setdefault(v,label)
for j in range(4):
    for par in range(2):
        levels=[k for k in range(j,4) if k%2==par]
        if not levels: continue
        vs=[(1,)] if len(levels)==1 else [(a,b) for a in range(15) for b in range(-14,15)
                    if gcd(a,abs(b))==1 and (a>0 or b>0)]
        for v in vs:
            Q=dict(zip(levels,v))
            eta=np.array([Q.get(s.bit_count(),0)*int(np.prod(
                [((s>>i)&1)-((s>>(j+i))&1) for i in range(j)],dtype=int)) for s in S])
            put(-collect(eta,eta),0,("PSD",j,levels,v))
for c in combinations_with_replacement(range(8),n):
    x,z,t=[sum(((a>>j)&1)<<i for i,a in enumerate(c)) for j in range(3)]
    R=np.array([F[orb(x,z)],F[orb(x,t)],F[orb(z,t)]])
    for v in ((1,1,1),(-1,-1,1),(-1,1,-1),(1,-1,-1)):
        put(-np.array(v)@R,1,("TRI",tuple(c.count(i) for i in range(8)),v))
labels=list(rows.values())
M=np.array(list(rows))
print("orbits",O,"tight PSD / triangles",sum(t[0]=="PSD" for t in labels),
      sum(t[0]=="TRI" for t in labels))
rng=np.random.default_rng(20261203)
# Solve the dual directly; vary the auxiliary cost to find a sparse certificate.
A=np.vstack([M[:,:-1],E])
bn=[(0,None)]*len(M)+[(None,None)]*len(E)
best=None
for it in range(100):
    costs=np.r_[np.exp(rng.uniform(-2,2,len(M)))*np.abs(M).max(axis=1),np.zeros(len(E))]
    lp=linprog(costs,A_eq=A.T,b_eq=obj,bounds=bn,method="highs")
    assert lp.success,lp.message
    ix=np.flatnonzero(abs(lp.x)>1e-8)
    isol=sp.linsolve((sp.Matrix(A[ix].T),sp.Matrix(obj)))
    if not isol: continue
    vs=next(iter(isol))
    if any(t.free_symbols for t in vs):continue
    assert all(t>=0 for i,t in zip(ix,vs) if i<len(M))
    assert sum(t*(M[i,-1] if i<len(M) else 1) for i,t in zip(ix,vs))==sp.Rational(9,4)
    score=(sum(i<len(M) and labels[i][0]=="TRI" for i in ix),
           len(ix),sum(len(str(t)) for t in vs))
    if best is None or score<best[0]: best=score,ix,vs
score,ix,vs=best
print("exact upper 9/4; score",score)
for i,t in zip(ix,vs):
    print(t,labels[i] if i<len(M) else ("diagonal layer",i-len(M)),
          (M[i] if i<len(M) else np.r_[E[i-len(M)],1]).tolist())
```
