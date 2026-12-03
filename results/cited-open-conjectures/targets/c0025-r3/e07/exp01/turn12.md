```python
from fractions import Fraction as F
from itertools import product
from math import gcd

# Count a second, disjoint 7-sector of the SAME permutation character.
# U=<u> is turn 9's frame subgroup, with pi(u)=21. Let P be a Sylow
# 7-subgroup containing U. |P|=343 but |C_G(u)|_7=49, so P is
# nonabelian, Z=Z(P) has order 7, and Q=P/Z is elementary abelian.
# A generator z of Z cannot be conjugate to any generator of U:
# their centralizers have different 7-parts. Since U is Sylow in the
# vertex stabilizer, this proves pi(z)=0. Every element whose 7-part
# generates a conjugate of Z is therefore on a zero column.
#
# The crucial parameter is b, the order of the image of N_{C_G(z)}(P)
# in GL(Q). Show 3|b without assuming an ATLAS 7-local centralizer.
# Put E=UZ=C_P(u), elementary abelian of order 49. Among its eight
# lines only Z has zero fixed points: conjugation in P sends U to
# all seven other lines by commutator shears. Thus N_G(E) preserves Z.
#
# Its diagonal action on (E/Z,Z) has order divisible by 9:
# (i) The automizer of U contains a 3. Indeed the M24 octad stabilizer
#     2^4:A8 has a section GL4(2) containing 7:3 (F8^* and Frobenius
#     on a 3-space). The kernels lifting to the frame normalizer are
#     2-groups, and Sylow conjugacy lifts the order-3 automizer.
#     All Sylow 7-subgroups of M24 are conjugate. As E is Sylow in
#     C_G(u), Sylow conjugacy there realizes this automizer in N_G(E).
#     This gives a factor 3 on E/Z.
# (ii) C_G(u) induces A7 or S7 on the labels of its fixed graph.
#     Its image of E has order 7, with kernel U on E. The normalizer
#     of this 7-cycle in A7 induces an automizer of order 3. Again
#     Sylow conjugacy in the preimage lifts it to N_{C_G(u)}(E).
#     It fixes E/Z and acts with order 3 on Z (which maps onto E/U).
#
# The kernel R of this diagonal action contains P, so P is Sylow in
# R. The Frattini argument lifts the diagonal image to N_G(E) cap
# N_G(P). Its action on E/Z is visible on Q, and its action on Z is
# the determinant on Q by the commutator pairing. Thus 9 divides the
# order of the image of N_G(P) on Q. The determinant image has order
# dividing 6. Its kernel has order b, hence 3|b.

p = 7
# Verify the two small order-3 automizers used above.
def frob(x):
    y = sum(((x >> i) & 1) << (2*i) for i in range(3))
    while y.bit_length() > 3:
        y ^= 0b1011 << (y.bit_length()-4)
    return y
def times_alpha(x):
    y = x << 1
    return y ^ 0b1011 if y & 8 else y
assert all(frob(times_alpha(x)) == times_alpha(times_alpha(frob(x)))
           and frob(frob(frob(x))) == x for x in range(8))
seven_labels = [(2*i) % 7 for i in range(7)]
inversions = sum(x>y for i,x in enumerate(seven_labels) for y in seven_labels[i+1:])
assert inversions % 2 == 0 and pow(2,3,7)==1 and 2!=1

# In K=C_G(z)/Z, Q is an abelian Sylow subgroup. Its automizer is
# exactly the above determinant-one image of order b. This is a
# 7'-group. Every nonidentity 7'-matrix in SL2(7) acts freely on the
# nonzero vectors: an eigenvalue 1 would make it unipotent.
def mm(X,Y):
    a,b,c,d = X
    e,f,g,h = Y
    return ((a*e+b*g)%7,(a*f+b*h)%7,(c*e+d*g)%7,(c*f+d*h)%7)
one = (1,0,0,1)
sl = [X for X in product(range(7),repeat=4) if (X[0]*X[3]-X[1]*X[2])%7==1]
for X in sl:
    if X==one or (X[0]+X[3])%7!=2:
        continue
    Y=one
    for _ in range(7):
        Y=mm(Y,X)
    assert Y==one

# Fusion in an abelian Sylow is controlled by its normalizer. Thus K
# has 48/b classes of nonidentity 7-elements. For each representative
# x in Q, the automizer of Q in C_K(x) is trivial by freeness.
# Burnside's normal p-complement theorem implies that exactly 1/49
# of C_K(x) is 7'-regular (i.e. has order prime to 7). Counting by
# the unique 7-part of an element gives EXACT 7'-mass 1-48/(49*b) in K.
# Over each 7'-element of K, six of the seven lifts have 7-part
# generating Z. Multiplying by the number of conjugates of Z yields
# the exact global mass 6/(7*a) * (1-48/(49*b)), where a=|N_G(Z):C_G(z)|.
cases = [(a,b, F(6,7*a)*(1-F(48,49*b)))
         for a in (1,2,3,6) for b in range(3,49,3) if 48%b==0]
extra = min(m for a,b,m in cases)
print("7-central zero sector: minimum, minimizing parameter pairs:",
      extra, [(a,b) for a,b,m in cases if m==extra])
assert extra==F(33,343)

# Disjointness matters: orders 29,33,39 have no 7-part. Turn 9's
# 7-part fixes 21 vertices rather than zero. In turn 10's 5-sector
# the counted image types on 36 fixed vertices have no 7 in their
# order, so the 7-part fixes all 36 and cannot generate this Z.
known = F(5474,37323)
remaining_lower = F(1,63) + F(77,1296) + extra
remaining_needed = F(118669,933075)
print("remaining zero mass >=",remaining_lower, "versus threshold",remaining_needed)
print("delta(Fi24'/Fi23) >=",known+remaining_lower,
      "excess over 89/325 >=",remaining_lower-remaining_needed)
assert known+remaining_needed==F(89,325) and remaining_lower>remaining_needed
```
