```python
from fractions import Fraction as F
from itertools import product

# Can the order-7 columns alone fill the gap after the six known zeros?
# Write U for the order-7 subgroup with 21 fixed vertices, P for a Sylow
# containing it, Z=Z(P), E=C_P(U)=UZ, and Q=P/Z. Every order-7 subgroup
# with a fixed vertex is conjugate to U, since Fi23 has 7-part exactly 7.
#
# From turns 9 and 12, a_U and a_Z are the automizer orders of U and Z;
# b is the order of the determinant-one part of the N_G(P)-image on Q.
# We have 3|b, b|48. The U-sector contributes at least 6/(7*a_U*9);
# the Z-sector contributes exactly 6/(7*a_Z)*(1-48/(49*b)).
# Identify every parameter case where these two sectors might not suffice.
gap = F(118669, 933075)
cases = {}
for au, az, b in product((3, 6), (1, 2, 3, 6), (3, 6, 12, 24, 48)):
    cases[au, az, b] = F(6, 7*au*9) + F(6, 7*az)*(1-F(48, 49*b))
hard = [key for key, value in cases.items() if value <= gap]
print("parameter cases needing another zero:", hard)
assert hard == [(6, 6, 3)]

# In this case the image A of N_G(P) in GL(Q) has order 18. Already
# the stabilizer of E/Z has order >=18: it induces 6 on E/Z from the
# U-automizer, and independently at least 3 on Z from the 7-cycle
# automizer in A7 (turn 12). Thus A preserves E/Z. It is a 7'-group,
# so has an invariant complement and is diagonal in this basis.
# Both its first-coordinate and determinant images have order 6.
# Its unique involution must consequently be diag(-1,1). This forces
# the whole diagonal group A below, including the scalar diag(2,2).
A = {(a,b) for a,b in product(range(1,7), repeat=2) if b in (1,2,4)}
assert len(A)==18 and (2,2) in A
# P has exponent 7: the seventh-power map Q -> Z is linear since P
# has class two and |Z|=7. Scalar 2 on Q acts by determinant 4 on Z,
# forcing that equivariant map to vanish.

# Take the line L spanned by (1,1), and write E' for its preimage in P.
stab = {(a,b) for a,b in A if a==b}
print("stabilizer of L:", sorted(stab))
assert len(stab)==3

# No noncentral line X of E' is conjugate to U. Otherwise a conjugator
# can first be adjusted in C_G(X) to carry E to E' (both are Sylows
# of the respective centralizers), and then in N_G(E') to carry P^g
# to P (both are Sylows there). This would carry E/Z to L in A.
#
# Nor can X be conjugate to Z. If it were, extend E' to a Sylow P'
# in C_G(X). Then Z(P')=X. On E', conjugation by P and by P' supplies
# two full transvection subgroups with distinct fixed lines Z and X.
# Their generated group contains -I. Verify in the basis (Z,X).
def mul(M,N):
    a,b,c,d=M
    e,f,g,h=N
    return ((a*e+b*g)%7,(a*f+b*h)%7,(c*e+d*g)%7,(c*f+d*h)%7)
upper=(1,1,0,1)
lower=(1,0,6,1)
w=mul(mul(upper,lower),upper)
assert mul(w,w)==(6,0,0,6)

# A lift of -I normalizes Z and acts by -1 there. In N_G(E') cap N_G(Z)
# consider the map giving the two diagonal actions on Z and E'/Z.
# Its kernel contains P, so Sylow conjugacy in the kernel realizes the
# same diagonal actions by an element normalizing P. Its image in A
# stabilizes L and has determinant -1, contradicting |stab|=3.

# Hence pi vanishes on a THIRD 7-sector: elements whose 7-part
# generates a conjugate of X. C_G(X) has 7-part 49: it contains E',
# and 343 would make X central in a Sylow. In C_G(X)/X the Sylow
# has order 7, so the 7'-fraction is >=1/7 (Frobenius divisibility
# for roots of x^m=1, m the 7'-part of the order). Six of seven lifts
# of each 7'-element have 7-part generating X. Its automizer has
# order at most 6. This gives another 1/49, disjoint from U and Z.
cases[hard[0]] += F(1,49)
seven = min(cases.values())
subtotal = F(5474,37323)
print("7-divisible zero mass alone >=", seven, "needed:", gap)
print("delta >=", subtotal+seven, "excess over 89/325 >=", seven-gap)
assert seven > gap

# The earlier 5-sector is disjoint even from this third sector:
# its zero image types have no 7-part, and its kernel fixes 36
# vertices pointwise, impossible for an order-7 element (0 or 21).
print("including the disjoint 5-sector: delta >=", subtotal+seven+F(77,1296))
```
