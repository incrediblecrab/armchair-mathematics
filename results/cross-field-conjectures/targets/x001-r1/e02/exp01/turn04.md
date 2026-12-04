```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import base64, json, zlib
from collections import Counter
from itertools import combinations, product
from importlib.util import find_spec
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

blob = 'c-oDUTMES>3`95NhZD-BdlC1)jdFc8#?b~TSU8!UBuxn+#o#(Qha?^voxZ%;_{c`h)FzH>)W<=iTUYw$^G5ZavawGlCJ2YS!$jW6e9~wv%Qo|!tt)-+yv4d7XyIKVa&b&$LfeFCZwbFy_Ma8D%q<P`t%JB0>4ha6a>8ZYrKMjSmvVIbGSp$V$KHwhi(oBX)iJqD*$rQQMKoNuQ8sI3u&h+eMK;GVWH$Ev08{Jr&j'
reps = json.loads(zlib.decompress(base64.b85decode(blob)))
R = np.array(sorted(v for v in product((-1,0,1), repeat=4)
                    if sum(x != 0 for x in v) in (2,4)
                    and next(x for x in v if x) == 1), dtype=int)
S = np.array(list(product((-1,1),repeat=4)), dtype=int)
print("Local solver modules:", {k:find_spec(k) is not None
      for k in ("cvxpy","clarabel","scs","cvxopt","z3")},flush=True)

# A normalized representative that is already a convex combination of
# entries and CHSH functionals is excluded at every tilt, including t -> 0.
def atoms(m):
    out = []
    for i,j in product(range(4),range(m)):
        a = np.zeros((4,m),dtype=int)
        a[i,j] = 2
        out.extend((a,-a))
    for I,J in product(combinations(range(4),2),combinations(range(m),2)):
        for v in product((-1,1),repeat=4):
            if np.prod(v) == -1:
                a = np.zeros((4,m),dtype=int)
                a[np.ix_(I,J)] = np.reshape(v,(2,2))
                out.append(a)
    return np.array(out).reshape(len(out),4*m).T

for rid,(den,ww) in enumerate(reps):
    I = np.flatnonzero(ww)
    m = len(I)
    if m < 4:
        continue
    B = R[I].T * np.array(ww,dtype=int)[I]
    T = np.array(list(product((-1,1),repeat=m)),dtype=int)
    D = S@B@T.T
    assert D.max()==den
    ii,jj = np.where(D==den)
    v = (S[ii,:,None]*T[jj,None,:]).reshape(-1,4*m)
    v = np.unique(v,axis=0)
    rank = Matrix(v.tolist()).rank()
    H = atoms(m)
    sol = linprog(np.ones(H.shape[1]), A_eq=H, b_eq=2*B.ravel(),
                  bounds=(0,None),method="highs")
    assert sol.success
    if sol.fun <= den+1e-8:
        use = np.where(sol.x>1e-8)[0]
        q = [Fraction(float(sol.x[i])).limit_denominator(10000) for i in use]
        assert sum(q)<=den and min(q)>0
        assert all(sum(int(vv)*u for vv,u in zip(row,q))==int(rhs)
                   for row,rhs in zip(H[:,use],2*B.ravel()))
        cert = [(int(i),str(w)) for i,w in zip(use,q)]
    else:
        y = [Fraction(float(x)).limit_denominator(10000)
             for x in sol.eqlin.marginals]
        assert max(sum(int(vv)*a for vv,a in zip(col,y)) for col in H.T)<=1
        lb = sum(int(vv)*a for vv,a in zip(2*B.ravel(),y))
        assert lb>den
        cert = "no; exact lower bound "+str(lb/den)
    # Free-spin counts on tight scalar strategies diagnose the small-tilt boundary.
    ga = np.count_nonzero((B@T[jj].T).T==0,axis=1)
    gb = np.count_nonzero((S[ii]@B)==0,axis=1)
    print("id",rid,"tight signed products",len(v),"span",rank,"/",4*m,
          "free (Alice,Bob)",dict(Counter(zip(ga.tolist(),gb.tolist()))),
          "CHSH decomposition",cert,flush=True)
```
