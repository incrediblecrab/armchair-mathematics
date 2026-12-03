```python
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
from fractions import Fraction as F
from itertools import combinations
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import differential_evolution

V=[(-1,0,0),(1,0,0),(0,-1,1),(0,1,1),(F(11,24),0,F(2,3)),(0,F(11,24),F(1,3))]
def L(p): return p[0]-p[1]-2*p[2]+1
def hull2(P):
    P=sorted(set(P))
    def half(S):
        Q=[]
        for p in S:
            while len(Q)>=2:
                a,b=Q[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]): break
                Q.pop()
            Q.append(p)
        return Q
    return half(P)[:-1]+half(reversed(P))[:-1]
S=[(p[1],p[2]) for p in V if not L(p)]
for a,b in combinations(V,2):
    if L(a)*L(b)<0:
        k=F(L(a),L(a)-L(b))
        S.append(tuple(a[j]+k*(b[j]-a[j]) for j in (1,2)))
S=hull2(S)
s=F(abs(sum(a[0]*b[1]-b[0]*a[1] for a,b in zip(S,S[1:]+S[:1]))),2)
print("section hull in (y,t), area, normalized lower bound:", S,s,s/F(17,16),flush=True)

P=np.array(V,float)
hull=ConvexHull(P)
ineq=np.unique(hull.equations.round(12),axis=0)
def facets(points):
    tri=points[ConvexHull(points).simplices]
    return np.cross(tri[:,1]-tri[:,0],tri[:,2]-tri[:,0])/2
N=facets(P)
triples={n:np.array(list(combinations(range(n),3))) for n in range(4,len(ineq)+4)}
def cost(Q):
    idx=triples[len(Q)]
    A=Q[idx,:3]; b=-Q[idx,3]
    use=np.abs(np.linalg.det(A))>1e-8
    pts=np.linalg.solve(A[use],b[use,:,None])[:,:,0]
    pts=pts[(pts@Q[:,:3].T+Q[:,3]<2e-8).all(axis=1)]
    pts=np.unique(pts.round(10),axis=0)
    if len(pts)<4 or np.linalg.matrix_rank(pts-pts[0],tol=1e-8)<3: return 0,None
    nc=facets(pts)
    idx=np.triu_indices(len(Q),1)
    D=np.cross(Q[idx[0],:3],Q[idx[1],:3])
    D=D[np.linalg.norm(D,axis=1)>1e-8]
    D/=np.linalg.norm(D,axis=1)[:,None]
    r=np.abs(nc@D.T).sum(axis=0)/np.abs(N@D.T).sum(axis=0)
    j=np.argmin(r)
    return r[j],D[j]
def parts(v):
    m,a,b,c=v
    q=np.array([m,-m,1.,-.5])
    cut=np.array([-c,1.,-b,-a])
    return [cost(np.vstack([ineq,q,k*cut])) for k in (1,-1)]
def objective(v): return 2*sum(w for w,_ in parts(v))
best=differential_evolution(objective,[(-1,1),(-.7,.7),(-1,2),(-1,1)],
                            seed=423,popsize=7,maxiter=45,tol=1e-5,polish=False)
print("symmetric two-level cuts: independent relaxation best",best.fun,
      "parameters",best.x,"lower-cell (fraction,axis)",parts(best.x))
```
