```python
import itertools as it
from collections import Counter
from math import factorial, prod, sqrt
import numpy as np
from scipy.sparse import coo_matrix, hstack, csr_matrix
from scipy.optimize import linprog

# Outer relaxation for arbitrary integrable densities, not just voxel constants.
# Bin all six fixed edge projections in pairs of lambda_i coordinates.
# Bin a midpoint projection in two different pair sums. On a barycentric
# voxel the three complementary-pair cuts split only the r=2 octahedron,
# into eight equal octants. Use just the masses of these subcells.
def outer(N):
    eh, mi, rhs = {}, {}, Counter()
    ev, mv = [], []
    mrows = {}
    j = 0
    for a in range(N//4+1):
      for b in range(a,N//3+1):
       for c in range(b,N//2+1):
        for r in (1,2,3):
         d=N-r-a-b-c
         if d<c: continue
         k=(a,b,c,d)
         mult=24//prod(factorial(x) for x in Counter(k).values())
         old=1+int(d<N//2)
         # Volume units here are 1/12 in the N-scaled lambda chart.
         w0=mult*old*(1 if r==2 else 2)
         E=Counter(it.combinations(k,2))
         for flags in (it.product(range(2),repeat=3) if r==2 else [(int(r==3),)*3]):
            # 3 pair partitions, represented by the member containing index 0.
            s=[a+k[i+1]+flags[i] for i in range(3)]
            s=sorted(min(x,N-1-x) for x in s)
            M=Counter(it.combinations(s,2))
            key=(k,tuple(sorted(M.items())))
            if key not in mrows:
                mrows[key]=j
                for p,v in E.items():
                    ev.append((eh.setdefault(p,len(eh)),j,v))
                for p,v in M.items():
                    mv.append((mi.setdefault(p,len(mi)),j,v))
                j+=1
            for p,v in E.items(): rhs[p]+=w0*v
    def matrix(v,l):
        i,jj,w=zip(*v)
        return coo_matrix((w,(i,jj)),shape=(l,j)).tocsr()
    E=matrix(ev,len(eh)); M=matrix(mv,len(mi))
    h=np.array([rhs[p] for p in eh])
    # Each midpoint bin has area one in (b,c), 4 or 8 bins per orbit;
    # three pair-of-partition choices per orbit-symmetrized point.
    lim=np.array([3*12*N*(4 if x==y else 8) for x,y in mi])
    sol=linprog(np.r_[np.zeros(j),1.],
                A_eq=hstack([E,csr_matrix((len(eh),1))]),b_eq=h,
                A_ub=hstack([M,csr_matrix(-lim[:,None])]),b_ub=np.zeros(len(mi)),
                bounds=(0,None),method="highs")
    assert sol.success, sol.message
    print(N,j,E.shape[0],M.shape[0],"outer lower bound",sol.fun,
          "target",1/sqrt(2),flush=True)
for N in (8,12,16,24,32,40,48):
    outer(N)
```
