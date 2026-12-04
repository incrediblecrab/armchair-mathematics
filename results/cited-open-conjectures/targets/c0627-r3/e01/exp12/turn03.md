```python
from itertools import product
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

# Test whole regions of capacity tables, rather than samples. Z_ij is the
# number of edge terms; row->X and col->Y flows count PAIRS of basis terms.
# All 41 arcs have maximum capacity t=Q-1. Their deficits d have weights
# 2 on basis arcs and 1 on edges, with w*d <= 8Q-30.
ij = [(i,5+j) for i in range(5) for j in range(6)]
arcs = ij + [(i,11) for i in range(5)] + [(5+j,12) for j in range(6)]
w = np.array([1]*30+[2]*11, dtype=np.int32)
U = ((np.arange(8192)[:,None] >> np.arange(13)) & 1).astype(np.int32)
E = np.column_stack([U[:,a]*(1-U[:,b]) for a,b in arcs])
size = E.sum(1)
X,Y = U[:,11],U[:,12]
# Net supply in each cut divided by Q, acting on z=(A rows,B cols,ell).
P = np.column_stack((U[:,:5]-X[:,None],Y[:,None]-U[:,5:11],2*(X-Y)))
eq = np.array([1]*5+[-1]*6+[1])
central = np.array([3,3,3,3,2,2,2,2,1,1,1,6])
assert eq@central == 11

def loss_bound(Q, F=None, k=0):
    # For every cut E, bound max sum_E d. A prior failed cut requires
    # F*d >= k. Each integer dual bound below follows just by summing
    # that inequality, w*d <= D, and 0 <= d_i <= t. No numerical LP
    # output is used to establish a bound.
    t,D = Q-1,8*Q-30
    f = np.zeros(41,dtype=np.int32) if F is None else E[F]
    hi = t*size
    for mu,lam in product(range(7), range(9) if F is not None else [0]):
        g = lam*f-mu*w
        p = np.maximum(0,g)
        delta = np.maximum(0,g+2)-p
        dual = (mu*D-lam*k+t*(p.sum()+E@delta))//2
        hi = np.minimum(hi,dual)
    return hi

def universal_profile(bound):
    # Floating MILP only proposes the 12 integers. Recheck every cut,
    # bounds, and the length equality exactly before counting success.
    rows = np.array([],dtype=int)
    upper = np.array([6]*5+[4]*6+[11])
    for _ in range(60):
        constraints = [LinearConstraint(eq,11,11)]
        if len(rows):
            constraints.append(LinearConstraint(P[rows],-np.inf,bound[rows]))
        res = milp(np.zeros(12),integrality=np.ones(12),
                   bounds=Bounds(np.zeros(12),upper),constraints=constraints)
        if res.x is None:
            return None
        z = np.rint(res.x).astype(np.int32)
        assert np.all((0<=z)&(z<=upper)) and eq@z == 11
        bad = np.flatnonzero(P@z > bound)
        if not len(bad):
            return z.tolist()
        # One copy of each violated coefficient vector, at its tightest RHS.
        keep = {}
        for n in bad:
            key = tuple(P[n])
            if key not in keep or bound[n] < bound[keep[key]]:
                keep[key] = n
        rows = np.union1d(rows,list(keep.values()))
    return None

for q in (16,32,64,256):
    Q,t = q//2,q//2-1
    maxloss = loss_bound(Q)
    # If the central profile fails, some cut loses at least need[n].
    need = t*size-Q*(P@central)+1
    candidates = np.flatnonzero(need <= maxloss)
    shapes = {}
    for n in candidates:
        a,b = int(U[n,:5].sum()),int(U[n,5:11].sum())
        key = (a,b,int(X[n]),int(Y[n]))
        shapes[key] = min(shapes.get(key,int(need[n])),int(need[n]))
    passed,miss = [],[]
    for (a,b,x,y),k in sorted(shapes.items()):
        F = (1<<a)-1 | (((1<<b)-1)<<5) | (x<<11) | (y<<12)
        bound = (t*size-loss_bound(Q,F,k))//Q
        z = universal_profile(bound)
        rec = ((a,b,x,y),k,z)
        (passed if z is not None else miss).append(rec)
    print("q, central potentially failing cuts, symmetry classes, "
          "entire classes certified, unresolved:",
          q,len(candidates),len(shapes),len(passed),len(miss),flush=True)
    print("unresolved (row count,col count,X,Y; required loss):",
          [(shape,k) for shape,k,_ in miss],flush=True)
    if q==16:
        print("q=16 conditional certificates (shape, loss, A/B/ell):",
              passed,flush=True)
```
