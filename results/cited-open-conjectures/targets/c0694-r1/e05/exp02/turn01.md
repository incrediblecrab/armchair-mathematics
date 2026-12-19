```python
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
from math import factorial, prod
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from sympy import Matrix

P = list(permutations(range(4)))
def typ(p):
    seen = set()
    parts = []
    for a in range(4):
        if a not in seen:
            k = 0
            while a not in seen:
                seen.add(a)
                k += 1
                a = p[a]
            parts.append(k)
    return {(1,1,1,1):0, (1,1,2):1, (2,2):2, (1,3):3, (4,):4}[tuple(sorted(parts))]
def mul(p,q):
    return tuple(q[a] for a in p)
types = list(map(typ,P))
sz = [types.count(i) for i in range(5)]
rep = [P[types.index(i)] for i in range(5)]
T = [p for p in P if typ(p)==1]
F = [p for p in P if typ(p)==4]
cube = Counter(mul(mul(a,b),c) for a in T for b in T for c in T)
print("T^3 coefficients by S4 type (1,2,22,3,4):", [cube[p] for p in rep])
assert all((cube[p] - int(p in T) - int(p in T+F)) % 3 == 0 for p in P)

# For the full Boolean equations Ax=1, A=sum_i T_i, the commuting
# coordinate operators give A^3-A=sum_i (T_i+F_i) mod 3.
# At each odd row this last sum counts occupied coordinate lines:
# two centers on the same line would share a transposition neighbor.
common = [sum(mul(t,p) in T for t in T) for p in rep]
print("same-line common-neighbor counts:", common)
assert min(common[i] for i in (0,2,3)) > 0
print("possible occupied-line counts:", [k for k in range(5) if (k-(24**2-1))%3==0])
# Therefore exactly two lines are occupied, one by T and one by F.
# Sum both exact integer equations over odd conjugacy/block-permutation
# orbits. Unknowns count centers per even orbit, without requiring that
# the center set be invariant. Normalize a center to identity.
shapes = list(combinations_with_replacement(range(5),4))
def parity(s): return sum(a in (1,4) for a in s)%2
ev = [s for s in shapes if not parity(s)]
od = [s for s in shapes if parity(s)]
def size(s):
    return factorial(4)*prod(sz[i] for i in s)//prod(factorial(k) for k in Counter(s).values())
def incidence(S):
    M = np.zeros((len(od),len(ev)),dtype=int)
    for j,s in enumerate(ev):
        for i,k in enumerate(s):
            for t in S:
                v = tuple(sorted(s[:i]+(typ(mul(t,rep[k])),)+s[i+1:]))
                M[od.index(v),j] += 1
    assert np.all(M.sum(axis=0)==24)
    return M
M = np.vstack([incidence(T),incidence(F)])
b = np.array([size(s) for s in od]*2)
lo = np.zeros(len(ev),dtype=int)
hi = np.array([size(s) for s in ev])
lo[0]=hi[0]=1
# Each coordinate line has at most one center; translated pin forbids
# a second center on its four lines or at a product of two swaps.
for j,s in enumerate(ev):
    if s.count(0)==3 or s==(0,0,1,1) or s==(0,0,4,4):
        hi[j]=0
print("orbit matrix, populations:", M.shape, sum(map(size,ev)),sum(map(size,od)))
J = np.flatnonzero(lo!=hi)
rhs = b-M@lo
Q = Matrix(M[:,J].tolist())
print("pinned ranks:",Q.rank(),Q.row_join(Matrix(rhs.tolist())).rank(),flush=True)
res = milp(np.zeros(len(ev)),integrality=np.ones(len(ev)),bounds=Bounds(lo,hi),
           constraints=LinearConstraint(M,b,b),options={"time_limit":50.0})
print("integer marginal:",res.message)
if res.x is not None:
    z=np.rint(res.x).astype(int)
    assert np.array_equal(M@z,b) and np.all(lo<=z) and np.all(z<=hi)
    print("verified total",sum(z),"nonzero entries",[(s,int(v)) for s,v in zip(ev,z) if v])
```
