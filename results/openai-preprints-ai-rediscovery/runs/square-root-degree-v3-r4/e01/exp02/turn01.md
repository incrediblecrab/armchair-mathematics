```python
from math import comb
import sympy as s
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def K(n,k,j):
    return sum((-1)**i*C(j,i)*C(n-j,k-i) for i in range(k+1))
print("11-bit K3:", [K(11,3,j) for j in (1,3,5)])
print("12-bit identity:", [65+8*K(12,3,j)+3*K(12,4,j) for j in (1,3,5)])
for b3 in (1,4):
    a,d=s.symbols('a d')
    W={1:s.Rational(9,4),3:a,5:d}
    def shell(k):
        return sum(K(12,k,j)*w for j,w in W.items())
    sol=s.solve([shell(0)-1,shell(3)-C(12,3)+2*b3],(a,d))
    print("b3",b3,"level masses",sol,"negative counts",[(C(12,k)-shell(k).subs(sol))/2 for k in range(13)])
```

