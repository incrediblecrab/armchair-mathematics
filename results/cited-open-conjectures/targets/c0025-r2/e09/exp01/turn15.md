```python
from fractions import Fraction as F
from itertools import product

T = F(89, 325)
He = 2**10 * 3**3 * 5**2 * 7**3 * 17
HN = 2**14 * 3**6 * 5**6 * 7 * 11 * 19

def certify(label, size, terms):
    s = sum(terms, F(0))
    D = size*s
    assert D.denominator == 1 and s > T
    print(label, "disjoint terms", list(map(str, terms)), "delta >=", s,
          "D >=", D, "325*Dmin-89*|G| =", 325*D-89*size)

# In an extraspecial Sylow 7-subgroup of He, every subgroup E of
# order 49 contains the center Z. Its seven lines other than Z
# are all conjugate under S: conjugation induces all shears.
lines = {(1,k) for k in range(7)}
assert {(1,(0+j)%7) for j in range(7)} == lines
# Thus such an E meets at most two ambient cyclic order-7 types.
# If |H|_7 <= 49 the same holds for H, by Sylow conjugacy. At
# least one of the three types certified in turn 14 is missed.
types = [F(5,49), F(4,49), F(33,343)]
certify("He, every 5- and 17-free H of 7-part at most 49",
        He, [F(3,25), F(2,17), min(types)])

# The two Sylow-7 local stabilizers require separate checks.
# For H=7^2:SL2(7), an element of order 3 fixes no nonzero vector
# on the kernel; its centralizer in SL2(7) is a split torus of
# order 6. Thus H has no 21. Count 21 in the distinguished-line
# normalizer (7:3 x L3(2)).2 as in turn 5.
certify("He / 7^2:SL2(7)", He, [F(3,25), F(2,17), F(1,21)])

# For H=7^(1+2):(3 x S3) there is no 4, hence neither 8 nor 28.
# For each distinguished line, all 42 order-4 elements in the
# commuting L3(2) produce order 28; the 7-part recovers the line.
m28 = F(6*42, 2*21*168)
# ATLAS He element orders: 8 occurs but 24,40,56,136 do not,
# so an 8-element has 2-group centralizer of order at most 1024.
certify("He / 7^(1+2):(3 x S3)", He,
        [F(3,25), F(2,17), m28, F(1,1024)])

# HN involution action H=2.HS.2. ATLAS local inputs: a 7A
# centralizer has order 420, and HS has no element of order 9,
# 21, or 25. The latter three odd orders thus miss H, as do
# 35 (N_HS(C7) has order 42 and its centralizer has no 5) and 19.
# In A12 the centralizer of a 7-cycle contains 7 x A5, hence is
# the whole HN centralizer. Its ambient automizer is 6: every
# multiplier on the seven points extends to an even permutation
# by correcting parity on the five remaining points.
c7 = 420
assert c7 == 7*60
m21, m35 = [F(6*k,6*c7) for k in (20,24)]

# For a cyclic group A of order 9, put C=C_HN(A).
# The exact mass whose 3-part generates a conjugate of A is
# phi(9)*|C_{3'}|/|N(A)|, with C_{3'} the SET of 3'-elements.
# Frobenius divisibility for m=|C|_{3'} implies that this set has
# size at least m, so the mass is >= 1/|C|_3 since |Aut(A)|=6.
# A Sylow 3 in HN lies in the maximal 3^(1+4).4.A5. Its center
# lies in the center of the extraspecial kernel: the quotient's
# Sylow 3 acts nontrivially on the 4-dimensional kernel quotient.
# Hence |Z(Syl_3(HN))|=3. No order-9 subgroup (one exists in A12)
# centralizes a Sylow 3, and |C|_3 <= 3^5. This counts ALL possible
# orders with this 3-part, disjoint from the other four terms.
m9part = F(1,3**5)
certify("HN / 2.HS.2", HN, [F(2,19), F(3,50), m21, m35, m9part])
```
