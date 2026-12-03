```python
from math import comb, gcd, lcm
from functools import reduce
import sympy as s
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,k,j):
    return sum((-1)**r*C(j,r)*C(n-j,k-r) for r in range(k+1))
kl=[(k,l) for k in range(4) for l in range(6-k) if (k+l)%2]
rows=[(i,j) for i in range(4) for j in range(5-i) if i+j>=3 or j==0]
H=s.Matrix([[K(3,i,k)*K(9,j,l) for k,l in kl] for i,j in rows])
print("rows",rows,"column types",kl)
for v in H.T.nullspace():
    h=[int(z*lcm(*(int(t.q) for t in v))) for z in v]
    h=[z//reduce(gcd,h) for z in h]
    print("annihilator",dict((p,z) for p,z in zip(rows,h) if z))
    N=sum(z*C(3,i)*C(9,j) for (i,j),z in zip(rows,h))
    a,b=s.symbols('a b', integer=True)
    D={(1,0):a,(2,0):b,(3,0):1,(0,4):9}
    print("0 =",s.expand(N-2*sum(z*D.get(p,0) for p,z in zip(rows,h))))
```
