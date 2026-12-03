```python
import numpy as np
from itertools import product, combinations
from scipy.optimize import linprog

# Tetrahedron parameterization: its four vertices are (+ + +), (+ - -),
# (- + -), (- - +) times R/4. The six edge vectors are (r_i +- r_j)/2.
# For signed normal n the maximum section certificate is
# 3 vol(Q) min_i |n_i| / ||R n||_infty (quadratic simplex spline).
# Optimize over ALL transverse planes, not just the four signed diagonals.
# Equivalently a normal in the polar parallelotope R^{-1}[-1,1]^3
# maximizes min_i |n_i|. In each orthant this is an LP in four variables.
signs=np.array(list(product([1,-1],[1,-1],[1])))
pairs=list(combinations(range(3),2))
def mu(R):
    A=np.vstack((R,-R))
    best=np.inf
    for s in signs:
        v=linprog([0,0,0,1],A_ub=np.c_[A*s,-np.ones(6)],
                  b_ub=np.zeros(6),bounds=[(1,None)]*3+[(0,None)],method='highs')
        best=min(best,v.fun)
    return best
def edges(R):
    return np.array([R[i]+s*R[j] for i,j in pairs for s in [1,-1]])
def d2(R):
    E=edges(R); x,y,z=E.T
    A=np.c_[2*x*y,2*x*z,2*y*z,-np.ones(6)]
    B=-(E*E).sum(1)
    # Outer approximation to the elliptope; negative eigenvectors supply cuts.
    for _ in range(35):
        res=linprog([0,0,0,1],A_ub=A,b_ub=B,
                    bounds=[(-1,1)]*3+[(0,None)],method='highs')
        a,b,c,t=res.x
        G=np.array([[1,a,b],[a,1,c],[b,c,1]])
        w,V=np.linalg.eigh(G)
        if w[0]>=-2e-6: break
        x,y,z=V[:,0]
        A=np.vstack((A,[-2*x*y,-2*x*z,-2*y*z,0]))
        B=np.r_[B,1.]
    return t,G
def obj(R):
    if abs(np.linalg.det(R))<1e-8:return (np.inf,0)
    # Avoid SDP cuts on shapes already excluded by the relaxed diameter.
    m=mu(R)
    t,G=d2(R)
    return np.sqrt(t)/m, np.linalg.eigvalsh(G)[0]
rng=np.random.default_rng(2163)
base=np.array([[1.5,1.5,0],[1,-1,1],[1,-1,-1]])
rows=[]
for j in range(320):
    if j<100:
        R=rng.integers(-3,4,(3,3)).astype(float)
    elif j<200:
        R=base+rng.normal(0,.35,(3,3))
    else:
        R=rng.normal(size=(3,3))
    a,l=obj(R)
    rows.append((a,l,R))
print("ratios < 1:",sum(r[0]<.99999 for r in rows),"/",len(rows))
# Look for genuinely distinct bad shapes, including ones whose optimal metric
# is close to rank two. Ratios <1 only falsify the section strategy.
elite=sorted(rows,key=lambda a:a[0])[:5]
for k,(a,l,R) in enumerate(elite):
    R=R.copy()/np.linalg.norm(R)
    for scale in [.12,.06,.03,.015,.007,.003]:
        for it in range(24):
            X=R+scale*rng.standard_normal((3,3))
            X/=np.linalg.norm(X)
            b,e=obj(X)
            if b<a:a,l,R=b,e,X
    print("localized ratio, metric min eigenvalue, singular value ratio:",
          round(a,6),round(l,6),round(np.linalg.cond(R),3))
    print(np.round(R/abs(R).max(),3))
print("reference ratio",obj(base))
```
