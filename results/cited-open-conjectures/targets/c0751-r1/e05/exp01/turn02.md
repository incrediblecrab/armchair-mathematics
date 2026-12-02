```python
from itertools import combinations, product
from collections import defaultdict
from math import gcd
import sympy as s

P = [(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),(-2,1),
     (-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5),(-3,-3),(3,3),(-3,3),(3,-3)]
D = defaultdict(list)
for i,j in combinations(range(18), 2):
    x,y = (P[j][h]-P[i][h] for h in (0,1))
    g = gcd(x,y)
    if (x,y) < (0,0):
        i,j,x,y = j,i,-x,-y
    D[x//g,y//g].append((i,j,g))
for d,cs in sorted(D.items()):
    if len(cs)>2:
        print("direction",d,cs)

# U=L8, V=L5, Y=L3=L6=L7=L10, Z=L2=L4=L9=L11,
# H=L1=L12, K=L0=L13. Other lengths are L14=L15, L16=L17.
U,V,Y,Z,H,K = xs = s.symbols('U V Y Z H K')
# Short displacement 1, long displacement 2 gives the factor identity
# {C,D,2} ~ {2A,2B}. At least two of the three left exponents coincide.
# After one carry, equality of two-factor products is unordered pair equality.
def cases(A,B,C,D):
    for eq,p,q in ((C-D,2*C,2),(C-2,4,D),(D-2,4,C)):
        for a,b in ((A,B),(B,A)):
            yield (eq,p-2*a,q-2*b)

branches = defaultdict(list)
for (i,eq1),(j,eq2) in product(enumerate(cases(U,Y,H,V)),enumerate(cases(V,Z,K,U))):
    A,b = s.linear_eq_to_matrix(eq1+eq2,xs)
    M, piv = A.row_join(b).rref()
    if 6 in piv:
        continue
    forms = tuple(next(iter(s.linsolve((A,b),xs))))
    if any(v.is_number and (v < 1 or v.is_integer is False) for v in forms):
        continue
    if (forms[0]-forms[1]).is_Integer and int(forms[0]-forms[1])%2:
        continue
    branches[forms].append((i,j))
print("patterns (U,V,Y,Z,H,K) with no constant positivity/integrality/parity obstruction:",len(branches))
for f,idx in branches.items():
    print(f,idx)
```
