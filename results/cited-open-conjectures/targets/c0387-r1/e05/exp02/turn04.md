```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb
import sympy as sp

H = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
X = [(*p,0,0) for p in H] + [(0,0,*p) for p in H]
A = sp.Matrix([[1,*x] for x in X])
K = A.T.nullspace()
assert A.rank() == 5
forms = [[int(v*sp.ilcm(*(a.q for a in b))) for v in b] for b in K]
ranks = Counter()
exceptions = []
for m,n in product(range(64), repeat=2):
    colors = [(a>>i)&1 for a in (m,n) for i in range(6)]
    affine = all(sum(v*c for v,c in zip(f,colors))==0 for f in forms)
    ranks[5 if affine else 6] += 1
    if affine:
        exceptions.append((m,n))
print("nontriangle homogeneous ranks",dict(ranks),"affine exceptions",exceptions)

# All nontriangle lattice points project to x5=x6=0.  Their span has
# codimension only two in the full homogeneous span when their rank is 6.
# Three triangle columns therefore participate in a nontrivial relation,
# but none can occur in any nontrivial quadratic binomial.
for d in (6,8):
    E = sp.eye(d)
    zero = [0]*d
    N = sp.Matrix([[1,*zero,0],[1,*zero,1]] +
                  [[1,*list(E.row(i)),0] for i in range(d) if i not in (4,5)])
    # Changing the heights of the unit vectors doesn't affect this rank.
    assert N.rank()==d
    print("centered d",d,"rank without triangle",N.rank(),"full rank",d+2)
for c in (0,1):
    # Quotient by the nontriangle affine span: coordinates x5,x6,z-c.
    U = sp.Matrix([[1,0,-1],[0,1,-1],[1-c,-c,-c]])
    print("constant hexagon height",c,"absolute quotient determinant",abs(U.det()))

# Direct lattice counts for the two exceptional assignments, independent
# of the pulling triangulation. B is the free sum of the two hexagons.
def gauge(x,y):
    return max(abs(x),abs(y),abs(x-y))
shell = Counter(gauge(x,y) for x,y in product(range(-7,8),repeat=2))
LB = [sum(shell[a]*shell[b] for a in range(k+1) for b in range(k-a+1))
      for k in range(8)]
S = [sum(LB[:j+1]) for j in range(8)]
for c in (0,1):
    L = []
    for k in range(8):
        total = 0
        for j in range(k+1):
            u = k-j
            if c==0:
                # The two lower triangle coefficients are independent
                # nonnegative integers of total a; e5 has coefficient j.
                total += sum((a+1)*LB[u-a] for a in range(u+1))
            else:
                # Lower coefficients are (u +/- x6)/2. Each integral
                # pair gives S(j), each strictly half-integral pair S(j-1).
                total += (u+1)*S[j] + (u*S[j-1] if j else 0)
        L.append(total)
    h = [sum((-1)**i*comb(8,i)*L[k-i] for i in range(k+1)) for k in range(8)]
    while not h[-1]:
        h.pop()
    print("constant",c,"L",L,"h*",h)
    
# An explicit degree-two hole for the constant-one exception.
T = [(0,0,0,0,1,0,1),(0,0,0,0,0,1,0),(-2,-2,0,0,-1,-1,0)]
V = [(*x,0,0,1) for x in X] + [(0,0,0,0,0,0,1)] + T
hole = (-1,-1,0,0,0,0,1)
assert all(tuple(a+b for a,b in zip(u,v))!=hole
           for u,v in combinations_with_replacement(V,2))
# half the sum of the three triangle vertices and the upper origin.
assert tuple(sum(v[i] for v in T+[V[12]]) for i in range(7))==tuple(2*a for a in hole)
print("constant one: verified point in 2Q with no degree-one decomposition",hole)
```
