```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Does a violation actually require six distinct vector lines on BOTH
# sides? Contract one pair with either relative sign, leaving every other
# vector unrestricted. Test membership in the convex hull of normalized
# signed CHSH matrices and signed single entries. This gives an all-ranks
# certificate for the contraction, unlike reoptimizing a list of angles.
edges=[(0,0,1),(1,0,-1),(1,1,1),(0,1,-1)]
def oriented(tables):
    N=np.zeros((6,6),dtype=int)
    for h,(a,b,o) in enumerate(edges):
        T=np.array(tables[h],dtype=int).reshape(3,3)
        N[3*a:3*a+3,3*b:3*b+3]=(-1)**(a*b)*(T if o==1 else T.T)
    return N,int(2*sum(tables[0]))
def cyclic(q):
    return oriented([[q[3*h+(j-i)%3] for i,j in product(range(3),repeat=2)]
                     for h in range(4)])
cases=[
    ("seed",cyclic((5,1,1,5,1,1,1,5,1,5,1,1))),
    ("denom6",cyclic((0,0,2,0,1,1,0,1,1,0,1,1))),
    ("denom9",cyclic((0,1,2)*4)),
    ("denom5",oriented([[0,0,1,1,0,1,0,2,0],
                        [0,0,1,1,0,1,1,1,0],
                        [0,1,1,1,0,0,1,1,0],
                        [0,1,1,1,0,1,0,1,0]]))]
def dictionary(n,m):
    rows=[]
    for i,j in product(range(n),range(m)):
        h=np.zeros((n,m),dtype=int)
        h[i,j]=2
        rows.extend((h.ravel(),-h.ravel()))
    for a,b in combinations(range(n),2):
        for c,d in combinations(range(m),2):
            for x,y,z in product((-1,1),repeat=3):
                h=np.zeros((n,m),dtype=int)
                h[a,c],h[a,d],h[b,c],h[b,d]=x,y,z,-x*y*z
                rows.append(h.ravel())
    return np.array(rows)
A=dictionary(5,6)
S=np.array([(1,)+s for s in product((-1,1),repeat=4)])
def gauge(N,d):
    v=N.ravel()
    lp=linprog(-v,A_ub=A,b_ub=np.full(len(A),2),
               bounds=(None,None),method="highs-ds")
    if not lp.success: raise RuntimeError(lp.message)
    # Exact primal reconstruction for A.T @ w == v; the dual is normalized
    # against every atom. Strong duality is verified by rational equality.
    active=np.flatnonzero(-lp.ineqlin.marginals>1e-9)
    w=[F(float(-lp.ineqlin.marginals[i])).limit_denominator(10**6) for i in active]
    assert min(w)>0 and np.array_equal(np.array(w,dtype=object)@A[active],v)
    x=np.array([F(float(t)).limit_denominator(10**6) for t in lp.x],dtype=object)
    assert max(A@x)<=2
    value=2*sum(w)/d
    assert v@x/d==value
    return value,x.reshape(5,6)
def contract(N,i,j,sg):
    B=N.copy()
    B[i]+=sg*B[j]
    return np.delete(B,j,axis=0)
for name,(N,d) in cases:
    hist=Counter(); worst=None; notsafe=[]
    for side,B in enumerate((N,N.T)):
        for i,j in combinations(range(6),2):
            for sg in (-1,1):
                V=contract(B,i,j,sg)
                beta=F(int(abs(S@V).sum(1).max()),d)
                mass,X=gauge(V,d)
                hist[(("within" if i//3==j//3 else "cross"),sg,beta,mass)]+=1
                if mass>1:
                    notsafe.append((side,i,j,sg,str(mass)))
                if worst is None or mass>worst[0]:
                    worst=mass,side,i,j,sg,X,V
    print(name,"exact counts (pair location,relative sign,beta_C,CHSH mass,count)",
          [(p,s,str(b),str(m),c) for (p,s,b,m),c in sorted(hist.items())],
          flush=True)
    if notsafe:
        mass,side,i,j,sg,X,V=worst
        print("uncertified contractions",notsafe)
        print("worst CHSH-hull separator, NOT a Frobenius violation:",
              str(mass),"side/i/j/sign",side,i,j,sg,
              "X",[[str(z) for z in row] for row in X],"Nfold/d",V.tolist(),d,
              flush=True)
    else:
        print("Every single signed pair contraction certified in all ranks.",flush=True)
```
