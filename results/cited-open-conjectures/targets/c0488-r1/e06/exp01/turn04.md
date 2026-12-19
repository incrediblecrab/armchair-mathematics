```python
from itertools import product
from math import prod
from collections import Counter
import sympy as sp

# In [u:x1:x2:x3:x4], index the Newton cubics by |b|<=3:
# F_b = u^(3-|b|) * product_{i,j<b_i}(x_i-j*u).
mons = sorted((b for b in product(range(4), repeat=4) if sum(b)<=3),
              key=lambda b:(sum(b),b))
box = list(product(range(3), repeat=4))
pure = [b for b in mons if 3 in b]
extra = sorted((b for b in mons if b not in pure), reverse=True)
assert len(pure)==4 and len(extra)==31
omega = sorted((p for p in product(range(4),repeat=5)
                if sum(p)==3 and 3 not in p[1:4]), reverse=True)
H = [sum(x*3**(3-i) for i,x in enumerate(p[:4])) for p in omega]

# Integer coefficient matrix after dehomogenizing; homogenization in
# degree 3 is an isomorphism, so its rank is the homogeneous rank.
fallcoeff = [(1,), (0,1), (0,-1,1), (0,2,-3,1)]
def cf(b,c):
    return prod(fallcoeff[i][j] if j<=i else 0 for i,j in zip(b,c))
coeff = sp.Matrix([[cf(b,c) for c in mons] for b in mons])
assert coeff.det()==1
E = sp.Matrix([[prod(p[i]-j for i in range(4) for j in range(b[i]))
                for b in mons] for p in box])
out = []
for k in range(32):
    basis = pure + extra[:k]
    cols = [mons.index(b) for b in basis]
    pts = [i for i in range(81) if all(E[i,j]==0 for j in cols)]
    rank = E.extract(pts,range(35)).to_DM().rank() if pts else 0
    assert (len(pts),35-rank)==(H[k],4+k)
    # Check the residual Hilbert vector using the staircase of the
    # actual retained points, independently of the upper-bound filters.
    Z = {box[i] for i in pts}
    assert all(tuple(x-int(l==j) for l,x in enumerate(p)) in Z
               for p in Z for j in range(4) if p[j])
    U = Counter(map(sum,box))
    z = Counter(map(sum,Z))
    a = tuple(U[i]-z[8-i] for i in range(9))
    assert (sum(a),sum(a[5:]))==(81-H[k],k)
    out.append((k,len(pts),rank))
    if k==6:
        print("r=10 extra exponents:",extra[:k])
        print("r=10 lex tuple, |Z|, eval rank, residual HF:",omega[k],len(pts),rank,a)
# At u=0 the four pure forms become x1^3,...,x4^3, excluding infinity.
print("full Newton coefficient determinant:",coeff.det())
print("all grid certificates (t, finite point count, exact cubic evaluation rank):",out)
```
