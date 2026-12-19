```python
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd

HN = 2**14 * 3**6 * 5**6 * 7 * 11 * 19
T = F(89, 325)

# HN has an involution t with centralizer 2.HS.2. If x in this
# centralizer has odd prime order p, tx has order 2p and determines
# both t and x. Thus the ambient mass obtained is #x/|C_HN(t)|.
# Through the central double cover of HS each x has a unique lift
# of order p, yielding a lower bound (#x in HS)/(4*|HS|).
#
# Bound N_HS(P7) using the degree-100 Higman-Sims graph. Around
# its base vertex the M22-orbits are the 22 points of the Witt
# design and its 77 hexads. An order-7 element fixes exactly one
# of the 22 points (M22 is 3-transitive with 7'-order triple
# stabilizer), hence no hexad and exactly two graph vertices.
m22 = 443520
assert m22//(22*21*20) == 48
l34 = m22//22
# In the fixed Witt point stabilizer L3(4), P7 is the projective
# Singer torus. Its normalizer has order 7*3 (field automorphisms
# of F64/F4). Thus N_HS(P7) has order at most 2*21. Sylow's
# congruence actually forces equality.
hs = 100*m22
N7 = [n for n in (21,42) if hs%n == 0 and (hs//n)%7 == 1]
assert N7 == [42] and (4**2+4+1)//gcd(3,4-1) == 7
m14 = F(6,4*N7[0])

# For p=11 the group order of HS is divisible by 11 just once.
# In M22 an 11-element fixes no Witt point: the point stabilizer
# L3(4) is 11-free. It fixes no hexad either. Hence its normalizer
# in HS stabilizes the unique fixed graph vertex, and lies in M22.
# The action on 22 points has two 11-cycles. Instead of assuming
# a centralizer from the ATLAS, use the standard HS Sylow
# normalizer 11:5, which gives this independent order-22 bound.
assert l34%11 != 0 and hs%(11*5) == 0 and (hs//55)%11 == 1
m22even = F(10,4*55)
print("HN order-14 and order-22 lower bounds:", m14, m22even)

# H=PSU3(8):3 has no order 14. Such an element would lie in its
# index-three socle. An order-7 element there has a unique order-7
# lift through the center of SU3(8); commuting projectively implies
# commuting with this lift. Its three eigenvalues are distinct, so
# the centralizer is contained in an odd-order torus.
triples = [x for x in combinations_with_replacement(range(7),3)
           if x != (0,0,0) and sum(x)%7 == 0
           and tuple(sorted((-8*i)%7 for i in x)) == x]
print("SU3(8) nontrivial order-7 eigenvalue exponent triples:", triples)
assert triples and all(len(set(x))==3 for x in triples)
h = 3 * (8**3 * (8**3+1) * (8**2-1) // gcd(3,8+1))
assert HN%h == 0 and gcd(h,55)==1

# From turn 5: HN has mass >=97/625 with distinguished 5-part,
# all from (D10 x U3(5)).2, and 11-singular mass >=1/11.
# There is no order 55, so these two sets are disjoint.
s = F(97,625) + F(1,11) + m14
d = HN*s
assert d.denominator == 1 and 325*d > 89*HN
print("HN / U3(8):3 index", HN//h, "delta >=", s, "D >=", d,
      "325*Dmin-89*|HN| =", 325*d-89*HN)

# Also measure how much these local sources contribute against A12.
# The cyclic 2+1 torus of PSU3(5) has order 8, with Weyl normalizer
# index 2. Its generators are regular, giving order-8 mass 4/16.
# Multiplying by the four generators of the distinguished 5 in
# (D10 x U3(5)).2 produces elements of order 40 with recoverable
# 5-part. A12 has no 40, 22 or 19.
m40 = F(4,20) * F(4,16)
a12sub = F(2,19) + m22even + m40
print("HN / A12: disjoint 19,22,40 subtotal >=", a12sub,
      "remaining deficit", T-a12sub, "(not an exclusion)")
```
