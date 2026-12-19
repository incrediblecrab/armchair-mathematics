```python
from pathlib import Path
import sys
work = Path("/tmp/ico_faces_ugtup8eb")
sys.path.insert(0, str(work))
src = r'''
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from math import lcm
from ico import E

masks=np.arange(4096)
V=((masks[None,:]>>np.arange(12)[:,None])&1).astype(np.int8)
T=np.stack([V[u]*V[v] for u,v in E])
EQ=np.vstack((np.ones(4096,dtype=np.int8),V))

def integers(vals):
    fs=[F(float(z)).limit_denominator(1000000) for z in vals]
    den=lcm(*(x.denominator for x in fs))
    ns=[int(x*den) for x in fs]
    dt=object if max([den]+list(map(abs,ns)))*10000 >= 2**62 else np.int64
    return np.array(ns,dtype=dt),den

def optimum(L,k):
    # Unit terminal demand; total palette is 2+h. A two-step walk
    # can replace at most h units, and any such replacement is possible.
    L=np.asarray(L,dtype=int)
    cols=np.flatnonzero(~T[L==1].any(axis=0))
    active=L!=1
    r=L[active]//2
    even=(L[active]%2==0)
    B=T[active][:,cols]*np.where(even,-1,1)[:,None]
    A=np.column_stack((EQ[:,cols],[-1]+[0]*12))
    B=np.column_stack((B,-r))
    a=np.array([2]+[1]*12)
    b=-even.astype(int)
    c=np.zeros(len(cols)+1); c[-1]=1
    sol=linprog(c,A_ub=B,b_ub=b,A_eq=A,b_eq=a,bounds=(0,None),method="highs-ds")
    assert sol.success, sol.message

    # Check the primal and dual in integer arithmetic; floating point
    # only proposes their supports and rational entries.
    nz=np.flatnonzero(sol.x>1e-10)
    xn,xd=integers(sol.x[nz])
    assert (xn>=0).all() and (A[:,nz]@xn==a*xd).all() and (B[:,nz]@xn<=b*xd).all()
    assert nz[-1]==len(cols)
    h=F(int(xn[-1]),xd)
    yz,dd=integers(np.r_[sol.eqlin.marginals,sol.ineqlin.marginals])
    y,z=yz[:13],yz[13:]
    assert (z<=0).all() and (y@A+z@B<=c.astype(int)*dd).all()
    assert F(int(y@a+z@b),dd)==h

    if k*h<=1:
        # Explicit masses for precisely the requested q,k feasibility LP:
        # multiply the optimum masses by k, add the unused mass to x_empty.
        j=cols[nz[:-1]]
        mass=k*xn[:-1]
        q=2*k+1
        empty=q*xd-int(mass.sum())
        assert empty>=0 and int(mass.sum())+empty==q*xd
        assert (V[:,j]@mass==k*xd).all()
        d=2*(k*xd-T[:,j]@mass)
        assert np.where(L%2==0,d<=L*xd,d>=(q-L)*xd).all()
    return 2+h
'''
(work/"exactlp.py").write_text(src)
from exactlp import optimum
import numpy as np, time
from collections import Counter
data=np.load(work/"k2.npz")
R,M=data["R"],data["M"]
start=time.monotonic()
hist=Counter()
labeled=Counter()
values=[]
for i,row in enumerate(R):
    v=optimum(row,2)
    values.append(str(v))
    hist[v]+=1
    labeled[v]+=int(M[i])
    if v>5/2:
        print("strict violation",i,v,row.tolist(),flush=True)
        break
    if i%100==99:
        print("exact optima checked",i+1,round(time.monotonic()-start,1),flush=True)
(work/"k2opt.txt").write_text("\n".join(values)+"\n")
print("chi_f : (orbits, labeled)",[(str(x),hist[x],labeled[x]) for x in sorted(hist)])
i=values.index(str(max(hist)))
print("maximum example",i,R[i].tolist())
```
