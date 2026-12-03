```python
from math import comb
from fractions import Fraction
import sympy as sp

# Test whether the moment density has a local description when the
# part-set bits of mu and of the outer tail are read from largest down.
def density_table(n):
    import numpy as np
    d = 1 << n
    K = 2*n
    drop = [m ^ (1 << (m.bit_length()-1)) if m else 0 for m in range(d)]
    rows = np.arange(d)
    z = np.array([[all((i>>h).bit_count() <= (j>>h).bit_count()
                       for h in range(n)) for j in range(d)] for i in range(d)],
                 dtype=np.int64)
    zi = np.eye(d,dtype=np.int64)
    for i in range(d-1,-1,-1):
        for j in np.flatnonzero(z[i,i+1:])+i+1:
            zi[i] -= zi[j]
    assert np.array_equal(z@zi,np.eye(d,dtype=np.int64))
    B = np.zeros_like(z)
    B[rows,drop] = 1
    co = []
    for j in range(K,-1,-1):
        co.append(B.copy())
        B = -(z@B@zi)
        B[rows,drop] += comb(K+1,j)
    assert not B.any()
    return co[::-1]

co = density_table(6)
# Use y=2/5, and multiply the density by 5^12.
V = sum((2**j)*(3**(12-j))*col for j,col in enumerate(co))
for k in (2,3,4):
    groups = {}
    for p in range(1<<k):
        for q in range(1<<k):
            remaining = 6-k
            sl = lambda m: slice(m<<remaining,(m+1)<<remaining)
            X = V[sl(p),sl(q)]
            if X.any():
                h = q.bit_count()-p.bit_count()
                groups.setdefault(h,[]).append(list(map(int,X.flat)))
    print("prefix bits",k,"(excess outer bits, nonzero prefixes, exact residual rank)",
          [(h,len(A),sp.polys.matrices.DomainMatrix
            .from_Matrix(sp.Matrix(A)).rank()) for h,A in sorted(groups.items())],
          flush=True)

y = sp.Symbol("y")
for n in range(1,5):
    co = density_table(n)
    def entry(p,q):
        return sp.factor(sum(int(C[p,q])*y**j*(1-y)**(2*n-j) for j,C in enumerate(co)))
    print("bits",n,"inner empty, outer tail masks in binary order:",
          [entry(0,q) for q in range(1<<n)],flush=True)
```
