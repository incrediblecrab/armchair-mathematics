```python
from itertools import accumulate
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

n = 6
seed = ((3,2,1,0,0,0), (2,1,1,0,0,0), (4,3,2,1,0,0))
pi = (2,4,0,5,1,3)
ij = [(i,j) for j in range(2,n) for i in range(1,j)]
P = [(6,7,8,8,9,10,8,9,10,10),
     (6,8,9,8,9,10,8,9,10,10),
     (7,8,9,8,9,10,8,9,10,10)]
D = len(ij)

def slack(t,x):
    L,U,V = [(0,*accumulate(z)) for z in t]
    H = {(0,j):L[j] for j in range(n+1)}
    H.update({(j,j):V[j] for j in range(n+1)})
    H.update({(i,n):L[n]+U[i] for i in range(n+1)})
    H.update(zip(ij,x))
    s = []
    for j in range(2,n+1):
        for i in range(1,j):
            s.extend((H[i,j]-H[i-1,j]-H[i,j-1]+H[i-1,j-1],
                      H[i-1,j-1]-H[i-1,j-2]-H[i,j]+H[i,j-1],
                      H[i,j-1]-H[i-1,j-1]-H[i+1,j]+H[i,j]))
    return np.array(s,dtype=int)

# After subtracting the translated first seed hive, write each inequality
# as A[r] @ z <= s[r]. Drop every inequality ANY good generator can relax.
# This gives one upper polyhedron for arbitrarily large gap multiplicities.
relaxed = set()
for k in range(6):
    b = (int(k==5),0,0,0,0,0)
    w = tuple(b[i] for i in pi)
    gaps = [max(0,w[i+1]-w[i])+int(i==k) for i in range(n-1)]
    a = tuple(sum(gaps[i:]) for i in range(n))
    d = tuple(u+v for u,v in zip(a,w))
    g = [sum(a[:j])+sum(w[:j]) for i,j in ij]  # added letters are all ones
    sg = slack((a,b,d),g)
    assert min(sg)>=0
    relaxed.update(np.flatnonzero(sg).tolist())

p = np.array(P[0])
E = np.eye(D,dtype=int)
s = slack(seed,p)
A = np.array([s-slack(seed,p+e) for e in E]).T
keep = sorted(set(range(len(s)))-relaxed)
print("retained original rhombus indices:",keep)
points = np.array(P)-p
assert np.all(points @ A.T <= s)

# Recover exact nonnegative Farkas multipliers; SciPy only proposes them.
def certify(c,h):
    T = np.vstack((A[keep].T,s[keep]))
    rhs = [*map(int,c),int(h)]
    res = linprog(np.ones(len(keep)),A_eq=T,b_eq=rhs,
                  bounds=(0,None),method="highs")
    if not res.success:
        return None
    y = [F(float(z)).limit_denominator(10**6) for z in res.x]
    assert min(y)>=0
    assert all(sum(int(t)*v for t,v in zip(row,y))==b
               for row,b in zip(T,rhs))
    return [(r,str(v)) for r,v in zip(keep,y) if v]

# The triangle in displacement coordinates is (u,v,v,0,...,0),
# 0 <= u <= v <= 1. Test its affine hull as well as all three sides.
queries = []
for name,c in [("z2-z1",E[2]-E[1])]+[(f"z{i}",E[i]) for i in range(3,D)]:
    queries.extend([(name+" <= 0",c,0),("-("+name+") <= 0",-c,0)])
queries.extend([("-z0 <= 0",-E[0],0),("z0-z1 <= 0",E[0]-E[1],0),
                ("z1 <= 1",E[1],1)])
num = 0
for name,c,h in queries:
    assert max(points @ c)==h
    y = certify(c,h)
    print(name, ":", y)
    num += y is not None
print("exact triangle halfspace certificates:",num,"of",len(queries))
print("applies simultaneously to every nonnegative multiplicity of generators 0..5:",
      num==len(queries))
```
