```python
from fractions import Fraction as F
from itertools import product
from math import comb, prod
import numpy as np
from sympy import Matrix

A = np.array([[2,-1,0,0], [-1,2,-1,0], [0,-2,2,-1], [0,0,-1,2]])
simple = np.eye(4, dtype=int)
roots = [tuple(a) for a in simple]
seen = set(roots)
for b in roots:
    for i, a in enumerate(simple):
        c = tuple(b - (A[i] @ b)*a)
        if c not in seen:
            seen.add(c)
            roots.append(c)
assert len(roots) == 48
idx = {b:k for k,b in enumerate(roots)}

# Adjoint Chevalley matrices over F_2: the signs on root strings disappear.
I = np.eye(52, dtype=np.uint8)
u = I.copy()
for i, a in enumerate(simple):
    x = I.copy()
    for k, b in enumerate(roots):
        if b == tuple(-a):
            x[48+i,k] = x[idx[tuple(a)],k] = 1
            continue
        r = 0
        while tuple(b-(r+1)*a) in seen:
            r += 1
        j = 1
        while tuple(b+j*a) in seen:
            x[idx[tuple(b+j*a)],k] = comb(r+j,j) % 2
            j += 1
    for h in range(4):
        x[idx[tuple(a)],48+h] = A[h,i] % 2
    assert np.array_equal((x@x)%2, I)
    u = (u@x)%2
for exponent in (1,2,4,8,16):
    print("regular unipotent: exponent, equals identity:", exponent, np.array_equal(u,I))
    if exponent in (8,16):
        assert np.array_equal(u,I) == (exponent == 16)
    u = (u@u)%2

# Check the root subsystem in each order-7 centralizer from turn 1.
for t in ((0,0,1,1), (1,1,0,0)):
    sub = [b for b in roots if np.dot(b,t)%7 == 0]
    rank = Matrix([list(b) for b in sub]).rank()
    print("order 7:", t, "vanishing root count and rank:", len(sub), rank)
    assert (len(sub),rank) == (6,2)
# Thus type A2. The unitary form is excluded even modulo its center:
# 72 does not divide 1176. The split SL3(2), times the central <s>,
# already accounts for all 1176 elements.
I3 = np.eye(3,dtype=np.uint8)
n4 = 0
for entries in product(range(2),repeat=9):
    x = np.array(entries,dtype=np.uint8).reshape(3,3)
    y = (x@x)%2
    n4 += int(not np.array_equal(y,I3) and np.array_equal((y@y)%2,I3))
assert n4 == 42

G = 2**24 * prod(2**d-1 for d in (2,6,8,12))
H = 6 * 2**12 * 15 * prod(2**(2*i)-1 for i in (1,2,3))
assert H%13 and H%17
# An element of order 16 or 28 in H maps into a subgroup of order 2
# of S3; its preimage is O8+(2). GL8(2) has no element of order 16.
# For order 28, the 7-part needs a dual pair of irreducible 3-spaces.
# Its centralizer on that pair is GL1(8), and on the remaining plane
# it is contained in O2^+(2) or O2^-(2), neither having order-4 elements.
mass = {13:F(1,13), 17:F(2,17), 28:F(2*n4,1176)}
# The regular unipotents in a split Borel are precisely the U-elements
# with all four simple coordinates nonzero. Each lies in a unique Borel.
mass["regular order 16"] = F(2**(24-4),2**24)
B = sum(mass.values())
print("certified disjoint masses:", mass)
print("degree, lower bound, certified count, excess:", G//H, B, B*G, B-F(89,325))
assert (B*G).denominator == 1 and B > F(89,325)
```
