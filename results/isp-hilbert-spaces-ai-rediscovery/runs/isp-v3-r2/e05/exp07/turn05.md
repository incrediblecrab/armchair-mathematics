```python
import itertools
from fractions import Fraction
from math import factorial
import sympy as sp

# Arbitrary exceptional activities, including deletion of columns:
# range(R_new - R_common) lies in R_common V_exceptional.
e, h = sp.Matrix([1,0]), sp.Matrix([1,1])
kron = sp.kronecker_product
V = sp.Matrix.hstack(*(kron(h+sp.I**(2*s)*e/4, h+sp.I**s*e/4) for s in range(4)))
clean = lambda A: A.applyfunc(sp.expand_complex).applyfunc(sp.simplify)
R0 = clean(sp.eye(4) + 3*V*V.H).inv()
S = [1,3]
W = V[:, S]
A = sp.diag(3,0,3,sp.Integer(10)**12)
R1 = clean(sp.eye(4) + V*A*V.H).inv()
D = sp.diag(-3,sp.Integer(10)**12-3)
assert clean(R1-R0 + R0*W*D*W.H*R1).is_zero_matrix

# For m exceptional roots and d=ceil(log2(m)), varying the low d
# eigenmodes at the maximizing mask gives a rotated Vandermonde block.
# Its Lagrange denominator at each root is >= (2/N)^(m-1) (m-1)!,
# using |z_s-z_t| >= 4 dist_cyclic(s,t)/N. Check the integer inequality.
for N in (4,8,16):
    for m in range(1, min(N,6)+1):
        for S in itertools.combinations(range(N),m):
            for s in S:
                prod = 1
                for t in S:
                    if t != s:
                        prod *= 2*min((s-t)%N,(t-s)%N)
                assert prod >= factorial(m-1)

# Exact spread of the leading terms in the log2 eigenvalue gaps on
# those d low bits. It is O(m log(eN/m)), not merely O(m log N).
for k in range(1,21):
    for d in range(k+1):
        assert sum((k-j)*2**j for j in range(d)) == (k-d+2)*2**d-k-2
print("Sparse-update identity, divided-difference bound, and low-bit spread checks passed.")
```
