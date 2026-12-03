```python
import itertools as it
import numpy as np
from collections import defaultdict
from functools import lru_cache
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

# Continuous dual: six identical edge potentials e, three identical folded
# midpoint potentials m. Certify sum e <= sum m pointwise on the simplex.
# Both potentials are piecewise affine, rather than piecewise constant.
# Break planes in N*lambda coordinates: y_i, y_i+y_j, y_i-y_j integral.
D = 24
residues = set()
for signs in it.product((-1,1), repeat=4):
    v = [np.array([D//2 + (signs[i]*D//2 if i>=k else 0)
                   for i in range(4)]) for k in range(5)]
    for a,b in it.combinations_with_replacement(v,2):
        A,B = sum(a),sum(b)
        for t in range(0,4*D+1,D):
            if min(A,B)<=t<=max(A,B):
                if A==B:
                    points=[a,b]
                else:
                    num=(B-t)*a+(t-A)*b
                    assert np.all(num%(B-A)==0)
                    points=[num//(B-A)]
                for p in points:
                    residues.update(it.permutations(p%D))
R=defaultdict(list)
for p in sorted(residues):
    assert sum(p)%D==0
    R[sum(p)//D].append(p)
print("Fractional vertex patterns:",{t:len(s) for t,s in R.items()},flush=True)

def setup(N):
    H=N//2
    en=[(i,j) for i in range(N+1) for j in range(i,N+1-i)]
    mn=list(it.combinations_with_replacement(range(H+1),2))
    E={p:i for i,p in enumerate(en)}
    M={p:i+len(E) for i,p in enumerate(mn)}
    def key(i,j): return (min(i,j),max(i,j))
    ei=np.zeros((N+2,N+2),int); mi=np.zeros((H+2,H+2),int)
    for (i,j),k in E.items(): ei[i,j]=ei[j,i]=k
    for (i,j),k in M.items(): mi[i,j]=mi[j,i]=k
    # Denominators of integration weights: 24*N^3 (edge), 6*N^2 (mid).
    eh=np.zeros(len(E),int); mh=np.zeros(len(M),int)
    for i in range(N):
      for j in range(N-i):
        for tri in [[(i,j),(i+1,j),(i,j+1)]]+(
            [[(i+1,j+1),(i,j+1),(i+1,j)]] if i+j<N-1 else []):
            l=[N-x-y+(min(N-x-y,x+y) if max(i,j)<H else 0) for x,y in tri]
            for (x,y),w in zip(tri,l):
                eh[E[key(x,y)]]+=sum(l)+w
    for i,j in it.product(range(H),repeat=2):
        for tri in [[(i,j),(i+1,j),(i+1,j+1)],[(i,j),(i,j+1),(i+1,j+1)]]:
            for x,y in tri: mh[M[key(x,y)]-len(E)]+=4
    assert sum(eh)==6*N**3 and sum(mh)==6*N**2
    pts=[]
    for r,rs in R.items():
        f=np.array(rs)
        for a in range((N-r)//4+1):
         for b in range(a,(N-r-a)//3+1):
          for c in range(b,(N-r-a-b)//2+1):
            d=N-r-a-b-c
            p=D*np.array([a,b,c,d])+f
            pts.append(p[np.all(np.diff(p,axis=1)>=0,axis=1)])
    P=np.concatenate(pts); nn=len(P)
    cols=[]; vals=[]
    def term(ids,w):
        cols.append(ids); vals.append(w)
    for i,j in it.combinations(range(4),2):
        x,y=P[:,i],P[:,j]; a,f=np.divmod(x,D); b,g=np.divmod(y,D)
        # Diagonal from (a+1,b) to (a,b+1).
        t=np.maximum(f+g-D,0)
        term(ei[a,b],D-f-g+t); term(ei[a+1,b],f-t)
        term(ei[a,b+1],g-t); term(ei[a+1,b+1],t)
    folds=[]
    for i in (1,2,3):
        q=P[:,0]+P[:,i]
        folds.append(np.minimum(q,D*N-q))
    for x,y in it.combinations(folds,2):
        a,f=np.divmod(x,D); b,g=np.divmod(y,D)
        t=np.minimum(f,g)
        term(mi[a,b],-(D-f-g+t)); term(mi[a+1,b],-(f-t))
        term(mi[a,b+1],-(g-t)); term(mi[a+1,b+1],-t)
    row=np.tile(np.arange(nn),len(cols))
    col=np.concatenate(cols); val=np.concatenate(vals); nz=val!=0
    A=coo_matrix((val[nz],(row[nz],col[nz])),
                 shape=(nn,len(E)+len(M))).tocsr()
    A.eliminate_zeros()
    return A,eh,mh,en,mn

for N in (4,8,12,16,20,24,32):
    A,eh,mh,en,mn=setup(N)
    h=np.r_[np.zeros(len(eh)),mh/(6*N**2)]
    obj=np.r_[-2*eh/(24*N**3),np.zeros(len(mh))]
    # Bounding the potentials removes nullspace degeneracy; every feasible
    # pair yields a lower bound regardless of the added bound.
    s=linprog(obj,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=[h],b_eq=[1.],
              bounds=[(-100,100)]*len(eh)+[(0,100)]*len(mh),method="highs-ipm",
              options={"time_limit":50})
    print("N, dimensions, bound:",N,A.shape,-s.fun if s.success else s.message,flush=True)
    if s.success:
        ww=np.rint(s.x*10**7).astype(np.int64)
        # Correct every edge potential down by ceil(positive residual / 6D).
        loss=max(0,(int(max(A@ww))+6*D-1)//(6*D))
        ww[:len(eh)]-=loss
        from fractions import Fraction
        lower=Fraction(int(eh@ww[:len(eh)]),2*N*int(mh@ww[len(eh):]))
        print("rational uniform lower bound:",lower,float(lower),
              "exceeds target:",2*lower**2>1,flush=True)
        if 2*lower**2>1: break
```
