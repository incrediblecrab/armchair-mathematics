```python
import itertools, math
from collections import Counter
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

V=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])
D=[(1,0,0),(0,1,0),(0,0,1),(0,1,1),(0,1,-1),(1,0,1),(1,0,-1),(1,1,0),(1,-1,0)]
def instance(n,h):
    k=np.array(list(itertools.product(range(-n,n),repeat=3)))
    k=k[np.all(k@V.T+n+np.array(h)>=0,axis=1)]
    if not len(k): return k,None,None
    mats=[]; g=[]
    for i,d in enumerate(D):
        keys,idx=np.unique(np.cross(k,d),axis=0,return_inverse=True)
        mats.append(sparse.csr_matrix((np.ones(len(k)),(np.arange(len(k)),idx)),shape=(len(k),len(keys))))
        g.extend([i]*len(keys))
    return k,sparse.hstack(mats,format="csr"),np.array(g)
# All corner-offset types with positive volume, using exact rational vertices of the cut cube.
from fractions import Fraction as F
import sympy as sp
from scipy.spatial import ConvexHull
U=np.vstack([np.eye(3,dtype=int),-np.eye(3,dtype=int),V,-V])
Ts=[]
for ids in itertools.combinations(range(len(U)),3):
    M=sp.Matrix(U[list(ids),:].tolist())
    if M.det(): Ts.append((ids,np.array(M.inv().tolist(),float)))
regions=[]
for h in itertools.product(*(range(int(np.minimum(v,0).sum()),int(np.maximum(v,0).sum())) for v in V)):
    b=np.r_[np.ones(3),np.zeros(3),np.array(h)+1,-np.array(h)]
    pts=np.unique(np.round([x for ids,T in Ts if np.all(U@(x:=T@b[list(ids)])<=b+1e-8)],9),axis=0)
    if len(pts)<4 or np.linalg.matrix_rank(pts-pts[0])<3:continue
    vol=F(ConvexHull(pts).volume).limit_denominator(10000)
    regions.append((h,vol,pts.mean(axis=0)))
print("regions",len(regions),"volume sum",sum(v for h,v,s in regions))
for n in [1,2,3,4,8]:
    hist=Counter(); deficits=Counter(); axuse=Counter()
    for h,v,s in regions:
        k,A,g=instance(n,h)
        if not len(k):
            hist[0]+=v;continue
        w=np.where(g<3,math.sqrt(2),1.)
        L=linprog(w,A_ub=-A,b_ub=-np.ones(len(k)),bounds=(0,None),method="highs")
        costs=[]
        for j in range(3):
            lines=set()
            for pt in k:
                i=3+2*j+int((pt+s)[j]<0)
                lines.add((i,tuple(np.cross(pt,D[i]))))
            costs.append(len(lines))
        hist[tuple([len(k),round(L.fun,6),*sorted(costs)])]+=v
        deficits[round(sum(costs)/3-L.fun,6)]+=v
        axuse[round(sum(L.x[g<3]),6)]+=v
    print("n",n,"(sites, LP in edge units, 3 opposite-pair costs):vol",dict(hist),"mean deficit",float(sum(a*b for a,b in deficits.items())),"coord line usage",dict(axuse),flush=True)
```
