```python
from math import comb
import sympy as s
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,r,j):
    return sum((-1)**i*C(j,i)*C(n-j,r-i) for i in range(r+1))
# Is a single distinguished coordinate enough for the final obstruction?
# Difference between its two restrictions has degrees 0,2,4 on the 11-cube.
H=s.Matrix([[K(11,r,j) for j in (0,2,4)] for r in range(4)])
h=H.T.nullspace()[0]
print("even-part shell matrix",H.tolist(),"annihilator",list(h))
d=s.symbols('d1:5') # numbers of negative k-sets containing the coordinate
for B in [[0,3,9,1,9],[0,4,13,4,1]]:
    # For (f(i=+) - f(i=-))/2, shell r sum is d[r+1] - (B[r]-d[r]).
    eq=s.expand(sum(h[r]*(d[r]-B[r]+((0,)+d)[r]) for r in range(4)))
    print("counts",B,"equation 0 =",eq)
    print("feasible local degrees",
          [(a,b,c,e) for a in range(2) for b in range(B[2]+1)
           for c in range(B[3]+1) for e in range(B[4]+1)
           if eq.subs(dict(zip(d,(a,b,c,e))))==0 and (B[3]-c+e)%5==0])
```
