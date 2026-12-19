```python
from itertools import combinations_with_replacement, product
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

# Remove the width cutoff. For each pair of height patterns, find the
# common affine constraints on *every* complementary-channel label fiber.
I = np.eye(13, dtype=np.int64)
a,u,v,b,w,z,L = I[:7]
E = list(I[7:])
O = 0*a
types = [(p,h-p) for h in (3,4,5) for p in range(1,h)]

def constraints(left, right):
    rows = set()
    def ge(x):
        if np.any(x):
            rows.add(tuple(map(int,x)))
    def eq(x):
        ge(x)
        ge(-x)
    def channel(T, R, U, V, typ):
        p,q = typ
        h = p+q
        F = [U]*p+[V]*q+[O]*(6-h)
        T = list(T)+[O]
        target = sum(F)+R
        eq(sum(T)-sum(F)-2*R)
        ge(R); ge(U-V); ge(V)
        for k in range(6):
            ge(T[k]-F[k])
            ge(T[k]-T[k+1])
            if k>=2:
                ge(F[k-2]-T[k])
        # lo_j=max(F_j,T_{j+1}), hi_0=T_0, hi_j=min(T_j,F_{j-1}).
        # The three triangle inequalities are
        # hi_i + sum_{j!=i} lo_j <= |F|+R.
        # For i>0, hi_i+lo_{i-1}=T_i+F_{i-1}, so expanding the
        # remaining maxima produces ordinary homogeneous linear rows.
        for i in (0,p,h):
            indices = [j for j in range(6) if j not in (i,i-1)]
            fixed = T[i] + (F[i-1] if i else O)
            for terms in product(*[(F[j],T[j+1]) for j in indices]):
                ge(target-fixed-sum(terms))
    channel(E,a,u,v,left)
    channel([L-x for x in reversed(E)],b,w,z,right)
    return np.array(sorted(rows),dtype=np.int64)

def integer_multiple(vec):
    rat = [Fraction(float(t)).limit_denominator(10**6) for t in vec]
    D = lcm(*(r.denominator for r in rat))
    return np.array([int(D*r) for r in rat],dtype=object)

def forced_rows(A):
    # Maximize the number of simultaneously strict inequalities in Ax>=0.
    # Homogeneity permits all such slacks to reach at least one.
    n,k = A.shape
    sol = linprog(np.r_[np.zeros(k),-np.ones(n)],
                  A_ub=np.c_[-A,np.eye(n)], b_ub=np.zeros(n),
                  bounds=[(None,None)]*k+[(0,1)]*n, method="highs")
    assert sol.success
    X = integer_multiple(sol.x[:k])
    Y = integer_multiple(-sol.ineqlin.marginals)
    slack = A@X
    # Only the following exact integer certificates are trusted:
    # positive primal slack, or a positive term in a zero dependence.
    assert min(slack)>=0 and min(Y)>=0 and all(Y@A==0)
    assert np.all((slack>0) ^ (Y>0))
    return A[slack==0], X

moves = np.array([r for r in product((-1,0,1),repeat=6)
                  if sum(r)==0 and any(r)],dtype=np.int64)
dims, exclusions = Counter(), defaultdict(list)
uncertified = []
for left,right in combinations_with_replacement(types,2):
    A = constraints(left,right)
    forced,X = forced_rows(A)
    K = forced[:,7:]
    d = 6-Matrix(K.tolist()).rank()
    dims[d] += 1
    # X is strict on all non-forced constraints. If width positivity
    # itself is forced to equality this type has no genuine parameters.
    actual = all(t>0 for t in (X[0],X[1]-X[2],X[2],X[3],X[4]-X[5],X[5]))
    if not actual:
        exclusions["empty positive-width family"].append((left,right))
        continue
    if d<=1:
        exclusions["degree at most one"].append((left,right))
    elif d==2:
        good = moves[((K@moves.T)==0).all(axis=0) &
                     ((A[:,7:]@moves.T)>=-1).all(axis=0)]
        if len(good)>=3:
            # At any integral relative-interior label of a full-dimensional
            # 2D fiber, every nonconstant inequality has integral slack >=1.
            # Three such moves therefore force at least four base labels.
            exclusions["degree two; base-three forces empty interior"].append((left,right))
        else:
            uncertified.append((left,right,len(good)))
print("All widths, unordered pairs of (upper run length, lower run length):")
print("Counts by maximum label-fiber dimension (allowing zero widths):",dict(dims))
for k,vs in exclusions.items():
    print(k,len(vs),vs)
print("Two-dimensional types not certified by unit moves:",uncertified)
```
