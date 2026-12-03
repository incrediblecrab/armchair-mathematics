```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

from itertools import combinations
from fractions import Fraction
from math import lcm
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Work in the original quadratic monomials, not in log masses. If w_i>=w_j,
# every (w_i-w_j)w_k is nonnegative, as is the product of any two ordered
# differences. Branch only on comparisons among the original 17 masses.
n = 17
F = (1 << n)-1
first = [18797,19245,19275,18733]
second_reps = [18797,19245,19277,19301,19813,21323,2861,4699,4811,4953,
               6505,6731,6745,6985,11557,18733,18765,18789,19019,19021,
               2349,2409,4683,4697,4809,4937,6729,18725,4681]
def rot(x,k):
    k %= n
    return ((x<<k)&F) | (x>>(n-k))
def rev(x):
    return int(format(int(x),"017b")[::-1],2)
second = np.array(sorted({rot(z,k) for s in second_reps
                          for z in (s,F^rev(s)) for k in range(n)}))
pending = []
for m in first:
    r = np.full(len(second),F)
    for it in range(n):
        r &= ((m&rot(r,-4)) | rot((F^m)&r,4) |
              (second&rot(r,-7)) | rot((F^second)&r,7))
    pending += [(m,int(s)) for s in second[r==0]]
assert len(pending)==390

ij=[(i,j) for i in range(n) for j in range(i,n)]
v=len(ij)
idx=np.zeros((n,n),dtype=int)
for k,(i,j) in enumerate(ij):
    idx[i,j]=idx[j,i]=k
unit=np.eye(v,dtype=np.int32)
edge=unit[idx]
Q,O=[],[]
for step,lens in ((4,(4,4,3,3,3)),(7,(4,3,4,3,3))):
    for s in range(n):
        part=np.roll(np.repeat(range(5),lens),s)
        cross=sum(edge[i,j] for i,j in combinations(range(n),2)
                  if min(j-i,n-j+i)<=2 and part[i]!=part[j])
        x,y=[edge[(s+t)%n,(s+t+3)%n] for t in (0,step)]
        Q.append(3*cross-13*(x+y))
        O.append(x-y)
Q,O=np.array(Q),np.array(O)

# Ignore square moments unless needed: unbounded y_ii may otherwise dominate
# branch selection. Off-diagonal incompatibilities are genuine rank-one tests.
pairs=list(combinations(range(n),2))
stats=Counter()
def certify(H,rr):
    # For H y <= rr, y>=0, verify z>=0, z H>=0, z rr<0 exactly.
    D=linprog(np.ones(len(rr)),A_ub=csr_matrix(-H.T),
              b_ub=np.zeros(v),A_eq=csr_matrix(rr[None,:]),b_eq=[-1],
              bounds=(0,None),method="highs")
    assert D.success,D.message
    ids=np.flatnonzero(D.x>1e-10)
    for cap in (1000,10**6,10**10):
        fr=[Fraction(float(x)).limit_denominator(cap) for x in D.x[ids]]
        den=lcm(*(x.denominator for x in fr))
        z=np.array([int(t*den) for t in fr],dtype=object)
        if min(z)>=0 and min(z@H[ids])>=0 and z@rr[ids]<0:
            return
    active=np.flatnonzero(np.abs(D.x[ids]@H[ids])<1e-8)
    basis=DomainMatrix.from_Matrix(Matrix(H[ids][:,active].T.tolist())).nullspace().to_Matrix()
    for row in basis.tolist():
        z=np.array([int(x) for x in row],dtype=object)
        if max(z)<=0:
            z=-z
        if min(z)>=0 and min(z@H[ids])>=0 and z@rr[ids]<0:
            return
    raise ArithmeticError("Farkas certificate not reconstructed")

def search(m,s,seconds):
    start=monotonic()
    orient=np.array([1 if (t>>p)&1 else -1 for t in (m,s) for p in range(n)])
    base=np.vstack((Q, O*orient[:,None]))
    # Q<0 in all 34 places can be scaled to Q<=-1 by homogeneity.
    rhs0=np.r_[-np.ones(34,dtype=int),np.zeros(34,dtype=int)]
    todo=[np.eye(n,dtype=bool)]
    visits=Counter()
    while todo and monotonic()-start<seconds:
        rel=todo.pop() # rel[i,j] means w_i >= w_j (transitively closed).
        ii,jj=np.where(rel & ~np.eye(n,dtype=bool))
        # Hasse edges suffice: all other ordered differences telescope.
        cover=(rel.astype(int)@rel.astype(int))[ii,jj]==2
        ii,jj=ii[cover],jj[cover]
        a=edge[jj]-edge[ii]  # -(w_i-w_j)w_k
        rows=[base,a.reshape(-1,v)]
        if len(ii)>1:
            t,u=np.triu_indices(len(ii),1)
            rows.append(a[t,ii[u]]-a[t,jj[u]])
        H=np.vstack(rows)
        rr=np.r_[rhs0,np.zeros(len(H)-len(base),dtype=int)]
        L=linprog(np.ones(v),A_ub=csr_matrix(H),b_ub=rr,bounds=(0,None),method="highs")
        visits["LP"]+=1
        if L.status==2:
            certify(H,rr)
            visits["exact leaves"]+=1
            continue
        assert L.success,L.message
        Y=L.x[idx]
        # Include every discrepancy against a known nonnegative factor
        # (w_k-w_l), not just w_k. This also handles fully sorted paths.
        tests=Y if not len(ii) else np.column_stack((Y,Y[:,ii]-Y[:,jj]))
        delta=tests[:,None,:]-tests[None,:,:]
        lo,hi=np.maximum(0,-delta.min(axis=2)),np.maximum(0,delta.max(axis=2))
        score=np.minimum(lo,hi)+0.04*np.maximum(lo,hi)
        score[rel|rel.T]=-1
        i,j=np.unravel_index(score.argmax(),score.shape)
        if score[i,j]<0:
            print("full-order outer-relaxation escape",m,s,
                  "descending order",np.argsort(-rel.sum(axis=1)).tolist(),flush=True)
            return "order escape",visits
        for p,q in ((i,j),(j,i)):
            todo.append(rel|(rel[:,p,None]&rel[None,q,:]))
    return ("certified" if not todo else "timeout"),visits

rng=np.random.default_rng(1709)
rng.shuffle(pending)
start=monotonic()
ok=[]
for it,(m,s) in enumerate(pending):
    if monotonic()-start>235:
        break
    typ,vs=search(m,s,10 if it<3 else 3)
    stats.update(vs)
    if typ=="certified":
        ok.append((m,s))
    if it<8 or (it+1)%20==0:
        print("pair",it+1,(m,s),typ,dict(vs),"certified so far",len(ok),
              "elapsed",round(monotonic()-start,1),flush=True)
print("exactly eliminated pairs:",ok,"aggregate",dict(stats),flush=True)
```
