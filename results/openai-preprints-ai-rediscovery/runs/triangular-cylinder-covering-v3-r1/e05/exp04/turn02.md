```python
import numpy as np
from itertools import product
from fractions import Fraction as F
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

# Coordinate tetrahedron Q:
#   y <= 5x, x <= 5y, x+y+3|z| <= 3.
# Vertices (0,0,+-1), (5/2,1/2,0), (1/2,5/2,0); volume 2.
# For unit coordinate columns, p=G12:
#   diameter² >= max(8(1-p), (15+5p)/2, 4)
# by testing the horizontal edge and averaging the four crossing edges.
# Equality at G13=G23=0, p=1/21. Worst half-shadow / J = 3/sqrt(160/21).
target_sq = F(189,160)
# The best individual transverse plane section only certifies cost 1:
# midpoint vectors are (3/2,3/2,0), (1,-1,1), (1,-1,-1).
# For every normal with all |n_i|>=1 some midpoint dot has magnitude >=3.
print("target squared:", target_sq, "single-section bound squared: 1")

def encode(edges):
    E = np.array(edges, dtype=int)
    cols = []
    off = 0
    for i,j in [(0,1),(1,2),(2,0)]:
        keys, inv = np.unique(E[:,[i,j]], axis=0, return_inverse=True)
        cols.append(inv.ravel()+off)
        off += len(keys)
    return np.array(cols).T, off

def inner_edges(n,k,a,b,c):
    # For every common shift delta in [a,a+1] x [b,b+1] x [c,c+1],
    # after division by k, these lattice triples land in nQ.
    out = []
    for i,j in product(range((5*n)//2+1),repeat=2):
        X,Y = k*i+a,k*j+b
        if 5*X < Y+1 or 5*Y < X+1: continue
        rem = 3*n*k-X-Y-2
        if rem < 0: continue
        for l in range(-n,n):
            Z = k*l+c
            if 3*max(abs(Z),abs(Z+1)) <= rem:
                out.append((i,j,l))
    return out

rng = np.random.default_rng(2161)
def packing(E):
    if not E: return 0
    A,m = encode(E)
    deg = np.bincount(A.ravel(),minlength=m)
    score = np.log(deg[A]).sum(axis=1)
    best = 0
    for strength in [0.05,0.2,0.5,1.0]*4:
        order = np.argsort(score+rng.gumbel(size=len(A))*strength)
        used = np.zeros(m,dtype=bool)
        picked = []
        for e in order:
            i,j,k = A[e]
            if not (used[i] or used[j] or used[k]):
                used[i]=used[j]=used[k]=True
                picked.append(e)
        assert np.unique(A[picked]).size == 3*len(picked)
        best = max(best,len(picked))
    return best

# Integrating the three counts of selected coordinate pairs over one common
# random shift gives exactly n²S, by Tonelli. The packing certificate below
# therefore applies to arbitrary Borel bases, not just grid-square bases.
for n,k in [(3,3),(5,3),(8,3),(12,2)]:
    counts = [packing(inner_edges(n,k,*d)) for d in product(range(k),repeat=3)]
    lower = F(sum(counts),n*n*k**3)
    print("mesh",n,"shift partition",k,"certified S >=",lower,
          "beats all metrics:", lower**2 >= target_sq)
    if lower**2 >= target_sq: break

def outer_edges(n):
    E = []
    for i,j in product(range((5*n+1)//2),repeat=2):
        if 5*(i+1)<=j or 5*(j+1)<=i: continue
        # Exact infimum of 5n(x+y) in this open square intersected with wedge.
        lo = max(5*i,j)+max(5*j,i)
        for l in range(-n,n):
            if lo+15*max(0,l,-l-1)<15*n:
                E.append((i,j,l))
    return E

# Exact pointwise upper bound: choose closed projected squares. The finite
# union then covers the closure of the dense open-cell interior of Q.
for n in [3,5,7]:
    A,m = encode(outer_edges(n))
    M = coo_matrix((np.ones(A.size),(np.repeat(np.arange(len(A)),3),A.ravel())),
                   shape=(len(A),m)).tocsc()
    ans = milp(np.ones(m),integrality=np.ones(m),bounds=Bounds(0,1),
               constraints=LinearConstraint(M,1,np.inf),
               options={'time_limit':12.})
    if ans.x is not None:
        chosen = ans.x>.5
        assert chosen[A].any(axis=1).all()
        print("outer grid",n,"pointwise S <=", F(int(chosen.sum()),n*n))
```
