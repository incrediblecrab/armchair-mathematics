```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F

E = [e for e in combinations(range(6),2) if e[0]//2 != e[1]//2]
ei = {e:i for i,e in enumerate(E)}
K=[]; rhs=[]; bonus=[]; names=[]; base=[]
def add(row,b,h,name,inbase=True):
    K.append(row); rhs.append(b); bonus.append(h); names.append(name)
    if inbase: base.append(len(K)-1)
eye=np.eye(13,dtype=int)
add(eye[12],7,-2,"g")
for i in range(12):
    add(eye[i],2,0,("even",E[i]))
    add(eye[12]-eye[i],1,0,("odd",E[i]))
for n in range(3,7):
    for C in permutations(range(6),n):
        if C[0]!=min(C) or C[1]>C[-1]: continue
        ce=[tuple(sorted(e)) for e in zip(C,C[1:]+C[:1])]
        if not all(e in ei for e in ce): continue
        chordless=sum(set(e)<=set(C) for e in E)==n
        for f in range(1,n+1,2):
            for neg in combinations(ce,f):
                r=(f-1)*eye[12].copy()
                for e in ce: r[ei[e]]= -1 if e in neg else 1
                add(r,0,2,(C,neg),chordless)
K=np.array(K); rhs=np.array(rhs); bonus=np.array(bonus)
idx={tuple(r):i for i,r in enumerate(K)}
auts=[p for p in permutations(range(6)) if all(tuple(sorted((p[u],p[v]))) in ei for u,v in E)]
acts=[]
for p in auts:
    order=[ei[tuple(sorted((p[u],p[v])))] for u,v in E]+[12]
    acts.append(np.array([idx[tuple(r[order])] for r in K]))
acts=np.array(acts)
T=np.array([[(s>>i)&1 for s in range(64)] for i in range(6)])
D=np.array([T[i]^T[j] for i,j in E])
P=np.vstack((D,np.ones(64,dtype=int)))
Q=2*T-1
# A common fixed layer of total mass a, marginal (a-1)/2, split vector c.
# The leftover balanced layer is a scaled octahedral cut polytope with intervals
# on the twelve edges. Odd signed closed walks give the interval feasibility test.
# Test the whole region with one certificate, rather than one point at a time.
bad=np.flatnonzero(K[:,12]>bonus)
bad=[i for i in bad if min(acts[:,i])==i]
print("base rows, total interval tests, orbits of exceptional tests:",len(base),len(K),len(bad))
def primal_min(c,A,b):
    res=linprog(c,A_ub=-A,b_ub=-b,bounds=(None,None),method="highs")
    assert res.success
    lam=[F(-float(v)).limit_denominator(10000) for v in res.ineqlin.marginals]
    nz=[(j,v) for j,v in enumerate(lam) if v]
    assert all(v>=0 for j,v in nz)
    assert all(sum(v*int(A[j,t]) for j,v in nz)==int(c[t]) for t in range(13))
    lo=sum(v*int(b[j]) for j,v in nz)
    x=[F(float(v)).limit_denominator(10000) for v in res.x]
    assert all(sum(int(h)*v for h,v in zip(row,x) if h)>=bb for row,bb in zip(A,b))
    assert sum(int(h)*v for h,v in zip(c,x) if h)==lo
    return lo
for i in bad:
    if i<25: continue
    # In (p,g) coordinates, failure of the empty one-unit layer means
    # K_i(p,g)<2. Work on the larger closed region K_i(p,g)<=2.
    A=np.vstack((K[base],-K[i])); b=np.r_[rhs[base],-2]
    stab=acts[acts[:,i]==i]
    reps=np.min(stab,axis=0)
    val={j:primal_min(K[j],A,b) for j in set(reps)}
    lo=np.array([val[j] for j in reps],dtype=object)
    H=K@P
    opt=linprog(np.ones(64),A_ub=H,b_ub=np.asarray(lo+bonus,float),
                A_eq=Q,b_eq=-np.ones(6),method="highs")
    if opt.success:
        z=np.array([F(float(v)).limit_denominator(100000) for v in opt.x],object)
        assert min(z)>=0 and all(Q@z==-1) and all(H@z<=lo+bonus)
        ans=("exact common layer",str(sum(z)),[(j,str(v)) for j,v in enumerate(z) if v])
    else:
        ans=("no common layer found",opt.status)
    print("orbit",len(set(acts[:,i])),names[i],"minima computed",len(val),ans,flush=True)
```
