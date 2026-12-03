```python
from collections import Counter
from fractions import Fraction as F
from itertools import permutations

# Independently recover the two ordinary rows on EVERY 11-singular
# column, without inputting the claimed order-33 centralizers or zeros.
gen = sum(1 << i for i in (0,1,5,6,7,9,11))
C = [0]
for i in range(12):
    C += [w ^ (gen << i) for w in C]
C = {w | ((w.bit_count() & 1) << 23) for w in C}
octads = [w for w in C if w.bit_count() == 8]
assert len(C) == 4096 and len(octads) == 759

# Coordinates are P^1(F23), infinity last. Verify both permutations
# directly on the Golay code: u has order 11 and j inverts u.
u = [(2*i) % 23 for i in range(23)] + [23]
j = [23] + [(-pow(i,-1,23)) % 23 for i in range(1,23)] + [0]
def move(w, p):
    return sum(1 << p[i] for i in range(24) if w >> i & 1)
for p in (u,j):
    assert {move(w,p) for w in C} == C
assert all(j[u[j[i]]] == u.index(i) for i in range(24))
fixed = [i for i in range(24) if u[i] == i]
assert fixed == [0,23] and not any(move(w,u)==w for w in octads)
# An order-11 lift in the simple frame normalizer exists since its
# kernel is a 2-group. Sylow conjugacy in the preimage of <u> lifts
# the inversion as well, so the G-automizer order is even.

# Besides the two fixed frame vertices, only their pair fiber can
# contribute. It is an affine space for F2^24/(C + span(pair)).
# An odd-order affine map has a fixed point. Its fixed dimension is
# its coinvariant dimension, computed here by binary elimination.
def rank(vectors):
    piv = {}
    for x in vectors:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)
dim = 24-rank([*C, *(1 << i for i in fixed),
               *((1 << i) ^ (1 << u[i]) for i in range(24))])
assert dim == 0
print("fixed frame positions, pair-fiber dimension, pi(u):", fixed, dim, 2+2**dim)

# The three fixed vertices commute. Use the standard Fischer point
# stabilizer chain Fi23, 2.Fi22, 2^2.U6(2) for an ordered commuting
# triple. The order-four kernel at the last step consists of the
# even products of the triple. Check its order independently by index.
G = 2**21*3**16*5**2*7**3*11*13*17*23*29
from math import prod
PSU = 2**15 * prod(2**i-(-1)**i for i in range(2,7)) // 3
assert G == 306936*31671*3510*4*PSU
assert next(i for i in range(1,11) if pow(4,i,11)==1) == 5
# The order-11 lift in SU6(2) has one irreducible unitary 5-block
# and one line. The GU torus has order (2^5+1)(2+1). Divide by the
# determinant image and the scalar center. No projective centralizer
# is lost: a nontrivial scalar times an order-11 lift has order 33.
c0 = 4*(2**5+1)*(2+1)//(3*3)
assert c0 == 44
# This is the pointwise centralizer on the triple. The normalizer of
# U=<u> is transitive there since U is Sylow in a vertex stabilizer.
# Its subgroup C_G(u) of index dividing 10 is also transitive, so
# its image has order 3 or 6. Apply Sylow's congruence and inversion.
opts = [(i,a) for i in (3,6) for a in (2,10)
        if G % (c0*i*a)==0 and (G//(c0*i*a))%11==1]
assert opts == [(3,10)]
print("pointwise centralizer, image order, automizer order:", c0, *opts[0])

# C_G(u)/U is A4: its normal four group is the even products of the
# fixed triple, cyclically permuted by the image of order 3. Since U
# is central Hall, C_G(u) is U x A4. All generators of U are fused.
# Thus the G-classes with nontrivial 11-part correspond bijectively
# to the A4-classes for a single chosen generator, with centralizers
# 11 times the local centralizers.
def mul(p,q):
    return tuple(p[i] for i in q)
A4 = {p for p in permutations(range(4)) if
      sum(x>y for i,x in enumerate(p) for y in p[i+1:])%2==0}
one = tuple(range(4))
todo = set(A4)
cols = []
assert 249458 % 11 == 0 and (G//249458) % 11 != 0
while todo:
    h = min(todo)
    cl = {mul(mul(p,h),tuple(p.index(i) for i in one)) for p in A4}
    todo -= cl
    o = 1 if h==one else 2 if mul(h,h)==one else 3
    f = 0 if o==3 else 3
    cols.append((11*o, 11*len(A4)//len(cl), f-1, 0, f))
cols.sort()
print("11-singular columns (order, centralizer, chi57477, chi249458, pi):", cols)
subtotal11 = sum(F(1,c) for _,c,_,_,f in cols if f==0)
assert sum(F(1,c) for _,c,_,_,_ in cols) == F(1,11)
large = subtotal11 + F(2,29) + F(2,117)
print("11-singular zero mass:", subtotal11, "large-prime subtotal:", large)
assert large == F(5474,37323)
```
