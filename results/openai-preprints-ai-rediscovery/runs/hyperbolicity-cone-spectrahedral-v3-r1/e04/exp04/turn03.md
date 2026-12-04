```python
import itertools as it
import sympy as sp

I, j = sp.eye(3), sp.ones(3, 1)
F = sp.kronecker_product(I, j).row_join(sp.kronecker_product(j, I))
G = F.row_join(sp.ones(9, 1))
v = sp.symbols("u v w x y r")
z, L = sp.symbols("z L")
weights = (*v, z)
assert F.rank() == G.rank() == 5
print("rank:", G.rank(), "kernel relation:", tuple(F.nullspace()[0]))

# Cauchy–Binet: coefficient of L^4 in det(L I_9 + G diag(weights) G^T).
# This is the determinant on the fixed five-dimensional column space of G.
minors = {}
compressed = 0
for S in it.combinations(range(7), 5):
    U = G[:, S]
    d = (U.T * U).det()
    omitted = tuple(k for k in range(7) if k not in S)
    minors[omitted] = d
    compressed += d * sp.prod(weights[k] for k in S)
print("Gram minors by omitted pair:", minors)
e2 = lambda x: sum(a*b for a,b in it.combinations(x, 2))
e5 = sum(sp.prod(S) for S in it.combinations(v, 5))
q = e5 + z * e2(v[:3]) * e2(v[3:])
assert sp.expand(compressed - 81*q) == 0
print("compressed determinant = 81*(e5(u,v,w,x,y,r) + z*e2(u,v,w)*e2(x,y,r))")
```
