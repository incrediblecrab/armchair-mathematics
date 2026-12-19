```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb

G = 2**14 * 3**6 * 5**6 * 7 * 11 * 19
T = F(89, 325)

# HN local input (ATLAS): for the central line P of E=5_+^(1+4),
# N_G(P)=E:(2_-^(1+4).5.4). Write B=2_-^(1+4) in N/E.
# B acts faithfully on V=E/P of dimension 4; its central involution
# acts as -I. B is symplectic (the multiplier is trivial on its
# commutators; in fact B and B:5 lie in the centralizer of P).
N = 5**5 * 32 * 5 * 4
assert G % N == 0 and N % 7 != 0

# A Sylow 5 in B:5 acts without fixed points on the nonzero
# elements of B/Z(B): its nontrivial irreducible F2-module has
# dimension 4. Thus its normalizer in B has size 2. There are
# 16*4 order-5 elements in B:5 outside B.
n5 = (32//2)*4

# Such a u acts on V as a single 4x4 Jordan block: End(V) has a
# basis of matrices representing the 16 cosets of Z(B) in B.
# They are independent since conjugation by B gives 16 distinct
# linear characters on these lines (nondegenerate commutator form).
# On these lines u fixes the identity and cycles the rest in threes
# of five, so dim C_End(V)(u) = 1+15/5 = 4, implying cyclicity.
#
# Adjust a lift x of u by E so conjugation on the Heisenberg
# coordinates (v,z) is the linear lift (uv,z); automorphisms
# inducing the identity on V and P are inner. Then x^5 lies in P.
# The fifth power of (v,z)x differs from x^5 by
# (1/2)<v, sum_{k=1}^4 (5-k)u^k v>. Compute that polynomial in
# J=u-I (J^4=0). This does not assume x^5=1.
coeff = [sum((5-k)*comb(k,j) for k in range(1,5) if k>=j)*3 % 5
         for j in range(4)]
assert coeff == [0,0,0,3]
# J^3 has rank one and kernel (im J^3)^perp by symplecticity.
# The fifth-power correction is therefore a NONZERO scalar times
# the square of a nonzero linear functional. For every possible
# x^5, at most 2/5 of the v can yield the identity.
survival = min(F(sum((a*t*t+b)%5 != 0 for t in range(5)), 5)
               for a,b in product(range(1,5),range(5)))
assert survival == F(3,5)
m25 = F(n5*5**5,N)*survival
# Every counted element has order 25 and its fifth power identifies
# P uniquely, so passing to all conjugates introduces no overcount.

# Also count elements of order 20 with 5-part generating P.
# B has at least 12 order-4 elements for either extraspecial sign.
# Enumerate the square form on B/Z(B); each nonsingular vector
# gives two order-4 elements. Such elements square to -I on V.
n4s = [2*sum((a*b+c*d+sign*(c+d))%2 for a,b,c,d
              in product(range(2),repeat=4)) for sign in (0,1)]
assert sorted(n4s)==[12,20]
# An order-4 lift exists by coprime splitting and centralizes P.
# Its centralizer in E is P since it fixes no vector on V.
# Multiply each of its 625 E-conjugates by each generator of P.
m20 = F(min(n4s)*625*4,N)

# A single 5-cycle in A12 commutes with a 7-cycle, impossible for
# P since N_G(P) is 7-free. The only other order-5 cycle shape is
# 5^2.1^2, whose symmetric centralizer (C5 wr S2) x S2 has no 4.
# Hence all of this particular order-20 mass misses A12, although
# A12 DOES contain other elements of order 20.
terms = {19:F(2,19), 22:F(1,22), 40:F(1,20), 25:m25, 20:m20}
s = sum(terms.values())
D = G*s
assert D.denominator==1 and s>T
print("order-5 quotient count",n5,"fifth-power coefficients",coeff,
      "min surviving fraction",survival,"order-4 counts by sign",n4s)
print("HN/A12 disjoint missed masses", {k:str(v) for k,v in terms.items()},
      "delta >=",s,"D >=",D,"325*Dmin-89*|G| =",325*D-89*G)
```
