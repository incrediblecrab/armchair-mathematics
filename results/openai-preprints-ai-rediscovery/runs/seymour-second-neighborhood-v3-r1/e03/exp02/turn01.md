```python
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

F = [{1,2,3}, {2,4}, {3,4}, {1,4}, {0}]
V = tuple(range(len(F)))

def matrix(U):
    A = {i: F[i].intersection(U) for i in U}
    S = {i: set().union(*(A[k] for k in A[i])) - A[i] - {i} for i in U}
    return {(i,j): int(j in A[i]) - int(j in S[i]) for i in U for j in U}

M = matrix(V)
D = {d: matrix(tuple(i for i in V if i != d)) for d in V}
Y = {1:(1,0,0,1,1), 2:(1,1,0,0,1), 3:(1,0,1,0,1)}
def residual(A,y,U):
    return tuple(sum(y[i]*A[i,j] for i in U) for j in U)
for d,y in Y.items():
    U = tuple(i for i in V if i != d)
    a,b = residual(D[d],y,U),residual(M,y,V)
    assert max(a) <= 0
    assert b == tuple(int(j==d)-int(j==1+d%3) for j in V)
    print("deletion",d,"surviving residual",a,"full residual",b)
z = tuple(sum(y[i] for y in Y.values()) for i in V)
assert residual(M,z,V) == (0,)*5
print("glued dual:",z)

# One feasibility LP, one variable per (deletion, surviving source).
K = [(d,i) for d in V for i in V if i != d]
A = [[D[d][i,j] if e==d else 0 for e,i in K] for d in V for j in V if j!=d]
A += [[M[i,j] for d,i in K] for j in V]
sol = linprog(np.zeros(len(K)), A_ub=A, b_ub=np.zeros(len(A)),
              A_eq=[[1]*len(K)], b_eq=[1], bounds=(0,None), method="highs")
assert sol.success, sol.message
q = [Q(float(t)).limit_denominator(10**6) for t in sol.x]
assert min(q)>=0 and sum(q)==1 and all(sum(a*t for a,t in zip(row,q))<=0 for row in A)
print("exact joint LP certificate:", {k:str(t) for k,t in zip(K,q) if t})
```
