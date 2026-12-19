```python
from itertools import combinations, product
from fractions import Fraction as F
from collections import Counter
import ctypes.util, importlib.util, shutil
import numpy as np
from scipy.optimize import linprog

print("executables", {s:shutil.which(s) for s in ("lrs","redund","cddexec","cddexec_gmp","normaliz","polymake","g++")})
print("libraries", {s:ctypes.util.find_library(s) for s in ("cddgmp","cdd","ppl","normaliz","gmp")})
print("modules", {s:bool(importlib.util.find_spec(s)) for s in ("cdd","ppl","highspy","PyNormaliz","sage")})

E=[(u,v) for u,v in combinations(range(6),2) if u//2!=v//2]
A=[]; b=[]
def row(d,r):
    A.append([d.get(i,0) for i in range(13)]); b.append(r)
row({12:-1},0); row({12:7},1)
for i in range(12):
    row({12:2,i:-1},0); row({12:1,i:1},1)
cycles=[(a,b,c) for a,b,c in product(range(2),range(2,4),range(4,6))]
cycles += [(2*i,2*j,2*i+1,2*j+1) for i,j in combinations(range(3),2)]
for C in cycles:
    J=[E.index(tuple(sorted((u,v)))) for u,v in zip(C,C[1:]+C[:1])]
    for n in range(1,len(C)+1,2):
        for H in combinations(J,n):
            row({i:(1 if i in H else -1) for i in J},n-1)
A=np.array(A); b=np.array(b)
# Chorded-cycle inequalities follow by adding the two inequalities on the
# pieces, giving the chord opposite signs so that each odd subset is odd.
T=np.array([[(s>>i)&1 for s in range(64)] for i in range(6)])
D=np.array([T[i]^T[j] for i,j in E])
eq=np.vstack((np.ones(64,dtype=int),T))
rng=np.random.default_rng(20261202)
seen=set(); qs=Counter(); fails=0
for _ in range(400):
    c=rng.normal(size=13); c[-1]=-rng.uniform(0,40)
    v=linprog(c,A_ub=A,b_ub=b,bounds=(None,None),method="highs").x
    # Rational reconstruction is accepted only after checking every inequality
    # and full rank of the tight rows over Q (via modular elimination).
    den=next(d for d in range(1,10001) if np.max(abs(v*d-np.rint(v*d)))<1e-7)
    h=np.rint(v*den).astype(np.int64)
    key=(den,*map(int,h))
    if key in seen: continue
    seen.add(key)
    slack=den*b-A@h
    assert min(slack)>=0
    M=A[slack==0].copy()%101; rank=0
    for j in range(13):
        inds=np.flatnonzero(M[rank:,j])
        if len(inds):
            t=rank+inds[0]; M[[rank,t]]=M[[t,rank]]
            pivot=M[rank]*pow(int(M[rank,j]),-1,101)%101
            M[rank+1:]=(M[rank+1:]-M[rank+1:,j,None]*pivot)%101
            rank+=1
    assert rank==13
    q=F(int(h[-1]),den); qs[q]+=1
    rhs=np.r_[2*den-4*h[-1],np.repeat(den-3*h[-1],6)]
    ub=np.r_[2*h[:12],4*h[-1]-2*h[:12]]
    r=linprog(np.zeros(64),A_ub=np.vstack((D,-D)),b_ub=ub,A_eq=eq,b_eq=rhs,method="highs")
    if not r.success:
        fails+=1
        if fails<=3: print("unresolved vertex",key,r.message)
        continue
    z=[F(float(y)).limit_denominator(100000) for y in r.x]
    assert min(z)>=0 and list(eq@np.array(z,object))==list(rhs)
    split=D@np.array(z,object)
    assert all(lo<=s<=hi for lo,s,hi in zip(-ub[12:],split,ub[:12]))
print("exact sampled vertices by q",dict(sorted(qs.items())),"without coloring certificate",fails)
```
