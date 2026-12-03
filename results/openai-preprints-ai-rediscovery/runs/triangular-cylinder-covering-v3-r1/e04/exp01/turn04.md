```python
import numpy as np
from itertools import combinations_with_replacement, permutations
from collections import defaultdict
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

# Separate the middle row's second moments from its full distribution.
# Also localize any obstruction by removing a fixed-width boundary strip
# ONLY from the curvature tests, leaving every saturation constraint intact.
def test(n):
    N=n+2
    orb=[v for v in combinations_with_replacement(range(n+1),4) if sum(v)==n]
    h=len(orb)
    den=defaultdict(lambda:defaultdict(float))
    mom=defaultdict(lambda:defaultdict(float))
    for o,v in enumerate(orb):
        for i,j,k,l in permutations(v):
            if i<=j and i+j<=n//2:
                den[i,j][o]+=1/24
                mom[i,j][o]+=((k-l)/N)**2/24
    def mat(rows):
        r=[];c=[];v=[]
        for i,row in enumerate(rows):
            for j,f in row.items():
                r.append(i);c.append(j);v.append(f)
        return coo_matrix((v,(r,c)),shape=(len(rows),h+1)).tocsr()
    mids=[(i,j) for i,j in den if i+j==n//2]
    A=mat(list(den.values())); M=mat([mom[p] for p in mids])
    y=np.array([(.25-((i-j)/N)**2)/2 for i,j in mids])
    U=[];sl=[];lab=[]
    for i,j in den:
        for di,dj in [(1,0),(0,1),(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)]:
            p=tuple(sorted([i+di,j+dj])); q=tuple(sorted([i-di,j-dj]))
            if p not in den or q not in den: continue
            row=defaultdict(float)
            for ij,f in [(p,1),(q,1),((i,j),-2)]:
                for o,v in mom[ij].items(): row[o]+=f*v
            row[h]=(2*(di+dj)**2+(di-dj)**2)/N**2
            U.append(row);sl.append(min((i+.5)/N,(j+.5)/N,.5-(i+j+1)/N))
            lab.append((i,j,di,dj))
    U=mat(U);sl=np.array(sl)
    for tol in [None,1/N**2,1/N]:
        for strip in [0,.04,.08]:
            ok=sl>=strip
            B=U[ok]; b=np.zeros(sum(ok))
            if tol is not None:
                B=vstack([B,M,-M]).tocsr(); b=np.r_[b,y+tol,-y+tol]
            r=linprog(np.r_[np.zeros(h),-1.],A_eq=A,b_eq=np.ones(A.shape[0]),A_ub=B,b_ub=b,
                      bounds=[(0,None)]*h+[(None,None)],method='highs')
            if not r.success:
                print(n,tol,strip,r.message,flush=True);continue
            u=-r.ineqlin.marginals[:sum(ok)]
            ids=np.flatnonzero(ok)[np.argsort(u)[-3:]]
            print(n,tol,strip,round(r.x[-1],5),[lab[z] for z in ids],flush=True)
for n in [24,40,56]:
    test(n)
```
