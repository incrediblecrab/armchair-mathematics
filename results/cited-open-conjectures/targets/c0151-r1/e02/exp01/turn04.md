```python
from itertools import combinations
from collections import Counter
import sympy as s

# Only the unresolved 10-cell template. Normalize total weight to 1.
# At a positive-weight maximum of P, deleting epsilon from cell i gives
# P(w)-P(w-epsilon*e_i) <= 2*epsilon*(Aw)_i by negative interlacing
# (first for rational weights, then by continuity). Homogeneity therefore
# forces (Aw)_i >= P(w) at every occupied cell. Proper supports already pass.
# If min_i (Aw)_i >= 4/9 implies T=w'Aw <= 16/27, four-colorability and
# Ando-Lin give P <= 3T/4 <= 4/9, excluding even an interior violation.
S=(-30,-29,-22,-11,1)
E=[(0,1),(0,4),(0,6),(0,8),(0,9),(1,2),(1,5),(1,7),(1,8),
   (2,3),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,8),(4,5),
   (4,6),(4,7),(5,9),(6,9),(7,8),(7,9),(8,9)]
A=s.zeros(10)
for i,j in E: A[i,j]=A[j,i]=1
colors=((0,),(1,3,9),(2,4,8),(5,6,7))
assert sorted(sum(colors,()))==list(range(10))
assert all(A[i,j]==0 for C in colors for i,j in combinations(C,2))
assert A*s.ones(10,1)==5*s.ones(10,1)
# Write Aw=(9*1+Fc)/18. A has a kernel, but T does not depend on it.
# Relax away nonnegativity of the original weights; retain only Fc >= -1.
D=s.eye(10)[:,:9]-s.eye(10)[:,9]*s.ones(1,9)
idx=(A*D).rref()[1]
B=D[:,list(idx)]; F=A*B; H=B.T*A*B; Hi=H.inv()
r=len(idx)
assert r==5 and s.ones(1,10)*F==s.zeros(1,r)
print("template",S,"basis indices",idx,"H",H.tolist())

# Exact maximum of c'Hc over the compact polytope Fc >= -1.
# Choose a maximizing face of least dimension. Its stationary equations
# for a basis I of tight constraints must be nonsingular: any nonzero
# homogeneous solution tangent to the face gives a constant-value line
# reaching a smaller face. Thus the enumeration below cannot miss a maximum.
out=[]; vertices=[]
for k in range(r+1):
    for I in combinations(range(10),k):
        if k:
            M=F[list(I),:]
            W=Hi*M.T
            L=M*W
            if not L.det(): continue
            c=-W*L.inv()*s.ones(k,1)
        else:
            c=s.zeros(r,1)
        deg=F*c
        if min(deg)<-1: continue
        value=(c.T*H*c)[0]
        out.append((value,I,tuple(c),tuple((v+9)/18 for v in deg)))
        if k==r: vertices.append(tuple(c))
mx=max(z[0] for z in out)
ub=s.Rational(1,2)+mx/324
print("distinct polytope vertices",len(set(vertices)),
      "feasible stationary systems by #active basis",sorted(Counter(len(z[1]) for z in out).items()))
print("max c'Hc",mx,"max T",ub,"target",s.Rational(16,27),
      "margin in P",s.Rational(4,9)-3*ub/4)
print("maximizing stationary witness (value,active,c,degrees)",next(z for z in out if z[0]==mx))

# Look for a shorter certificate even than the face enumeration: since c is
# a convex combination of vertices, a bound on all bilinear vertex pairs
# suffices. Print the integer-scaled vertex list if short.
V=s.Matrix(sorted(set(vertices)))
M=V*H*V.T
print("vertex-pair upper bound on c'Hc",max(M),
      "histogram",sorted(Counter(M).items()))
if len(V.tolist())<=40: print("vertices",V.tolist())
```
