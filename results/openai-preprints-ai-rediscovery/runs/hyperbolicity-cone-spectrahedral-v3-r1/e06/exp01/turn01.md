```python
import itertools as it
import sympy as S
from sympy.polys.matrices import DomainMatrix
from importlib.util import find_spec

# Relabel the unique basis consisting of two full pairs as pairs 0 and 1.
x = S.symbols("x0:4")
pairs = list(it.combinations(range(4), 2))
triples = [S.prod(x[i] for i in I) for I in it.combinations(range(4), 3)]
p = S.expand(x[0]**2*x[1]**2 + 4*sum(x)*sum(triples))
for i in [0, 2]:
    print("pair", i, "target a =", S.factor(p.diff(x[i], 2)/2))

# Reconstruct a Kummer pencil via its cubic kernel-vector equations
# L(x) f(x) = p(x) g. Use the full cubic space vanishing on the
# four axes and the five singular difference points, so that choosing
# a smaller cubic basis later amounts to a constant compression.
f = [x[0]**2*x[1], x[0]*x[1]**2] + [
    x[i]*x[j]*(x[i]+x[j]) for i,j in pairs if (i,j)!=(0,1)
] + triples
m = len(f)
upper = list(it.combinations_with_replacement(range(m), 2))
cols = [(k,i,j) for k in range(4) for i,j in upper]
mon = [e for e in it.product(range(5),repeat=4) if sum(e)==4]
row = {(i,e): i*len(mon)+t for i in range(m) for t,e in enumerate(mon)}
entries = {}
for c,(k,i,j) in enumerate(cols):
    for a,b in {(i,j),(j,i)}:
        for e,v in S.Poly(x[k]*f[b],*x).terms():
            entries[row[a,e],c] = v
for i in range(m):
    for e,v in S.Poly(p,*x).terms():
        entries[row[i,e],len(cols)+i] = -v
M = S.MutableSparseMatrix(m*len(mon),len(cols)+m,entries)
ns = DomainMatrix.from_Matrix(M).nullspace().to_Matrix()
print("pencil-equation matrix", M.shape, "kernel dimension", ns.rows)
print("dimension of attainable right-hand sides", ns[:,len(cols):].rank())
print("PSD solvers present:", [t for t in ("cvxpy","cvxopt","clarabel","scs") if find_spec(t)])
```
