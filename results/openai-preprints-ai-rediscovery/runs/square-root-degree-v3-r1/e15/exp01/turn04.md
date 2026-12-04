```python
import math
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

def C(n,k):
    return math.comb(n,k) if 0 <= k <= n else 0

def K(n,j,k):
    return sum((-1)**i*C(k,i)*C(n-k,j-i) for i in range(j+1))

def screen(n,d):
    # Keep the actual majority seed on d bits. A correction product with at
    # most r factors touching unused bits has unused-block degree at most r.
    # Joint Hamming layer *counts* do not require the gate to be symmetric.
    m,s=d,n-d
    cells=[(k,l) for k in range(m+1) for l in range(s+1)]
    W=np.array([C(m,k)*C(s,l) for k,l in cells],dtype=np.int64)
    g=np.array([n+1-2*(k+l) for k,l in cells],dtype=np.int64)
    mass=1<<n
    step=1<<(n-d+1)
    target=step*(((mass+math.isqrt(d*mass**2))//2)//step+1)
    print("n,d",n,d,"rounded target",F(2*target,mass)-1,flush=True)
    # Complementing the output and negating all inputs interchanges the
    # two objectives and preserves bidegree; the odd majority seed is fixed.
    first=None
    for r in range(min(s,d)+1):
        deg=[(i,j) for i in range(m+1) for j in range(s+1) if i+j>d or j>r]
        A=np.array([[K(m,i,k)*K(s,j,l) for k,l in cells] for i,j in deg],dtype=np.int64)
        L=linprog(-g,A_eq=csr_matrix(A),b_eq=np.zeros(len(A)),bounds=list(zip(0*W,W)))
        assert L.success,L.message
        # Regardless of numerical accuracy, these rational multipliers give
        # a rigorous layer-box upper bound by weak duality.
        lam=[F(-float(q)).limit_denominator(10**7) for q in L.eqlin.marginals]
        res=[F(int(h))-sum(t*int(a) for t,a in zip(lam,col)) for h,col in zip(g,A.T)]
        ub=sum(int(w)*max(F(0),v) for w,v in zip(W,res))
        slack=ub-target
        print("  extra degree",r,"upper gain",round(float(2*ub/mass-1),8),
              "exact excludes",slack<0,flush=True)
        if slack<0: continue
        if first is None: first=r
        if r not in (first,min(s,d)): continue
        # An integer basis for the bivariate count generating polynomial:
        # Y^j(1+Y)^(s-j) (1+X)^(m-D_j) U_j(X), D_j=min(m,d-j).
        # Each negative-bit monomial with (a,j) variables contributes
        # U_j(X)=X^a(1+X)^(D_j-a), times its integer Möbius coefficient.
        J=[(i,j,min(m,d-j)) for j in range(r+1) for i in range(min(m,d-j)+1)]
        B=np.array([[C(s-j,l-j)*C(m-D,k-i) for i,j,D in J]
                    for k,l in cells],dtype=np.int64)
        assert np.all(A@B==0)
        obj=g@B
        assert np.all(obj%step==0)
        lo=0*W; hi=W.copy()
        for h,(v,w) in enumerate(zip(res,W)):
            if v>0: lo[h]=max(0,int(w)-int(slack//v))
            if v<0: hi[h]=min(int(w),int(slack//(-v)))
        # Count variables as explicit integer rows as well: enables branching
        # directly on the narrow near-saturation intervals of the dual cut.
        b=len(J); c=len(W)
        M=np.block([[B,-np.eye(c,dtype=int)],
                    [(obj//step).reshape(1,-1),np.zeros((1,c),dtype=int)]])
        R=milp(np.zeros(b+c),integrality=np.ones(b+c),
               bounds=Bounds(np.r_[np.full(b,-np.inf),lo],np.r_[np.full(b,np.inf),hi]),
               constraints=LinearConstraint(csr_matrix(M),np.r_[np.zeros(c),target//step],
                                             np.r_[np.zeros(c),np.inf]),
               options={"time_limit":22,"mip_rel_gap":0})
        print("    joint count MILP:",R.message,flush=True)
        if R.x is not None:
            v=np.rint(R.x[:b]).astype(np.int64)
            y=B@v
            assert np.all(y>=0) and np.all(y<=W) and int(g@y)>=target
            print("    exact relaxed witness gain",F(2*int(g@y),mass)-1,
                  "quotients",tuple(map(int,v)),flush=True)

for n,d in [(15,7),(17,9),(21,11)]:
    screen(n,d)
```
