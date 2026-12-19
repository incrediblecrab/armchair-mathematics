```python
from fractions import Fraction as F
from math import gcd

T = F(89, 325)
Ru = 2**14 * 3**3 * 5**3 * 7 * 13 * 29

# ATLAS Ru: C_Ru(t) = C2^2 x Sz(8) for a 2B involution t
# in the first factor. Count elements whose unique involution is
# conjugate to t. Inside C(t) these are exactly (t,y) with y odd.
# Every such element determines t, so there is no overcount.
q = 8
sz = q*q*(q*q+1)*(q-1)
# The three odd tori have prime orders; their normalizer indices
# over the tori are 4, 2, 4 respectively.
normalizer = {5:20, 7:14, 13:52}
odd = {1:1, **{p:(sz//n)*(p-1) for p,n in normalizer.items()}}
assert sum(odd.values()) + (q*q+1)*(q*q-1) == sz
evenB = {2*k:F(v,4*sz) for k,v in odd.items()}
print("Ru exact masses by order with 2B as unique involution:",
      {k:str(v) for k,v in evenB.items()})

def cert(label, G, terms):
    s = sum(terms,F(0))
    D = s*G
    assert D.denominator == 1 and s > T
    print(label, "terms", [str(x) for x in terms], "mass", s,
          "count", D, "325*count-89|G|", 325*D-89*G)

# For the maximal H=2^6:G2(2), an odd-order 7 acts with no
# nonzero fixed vector on its symplectic 6-space: the two dual
# nontrivial F2 irreducibles have dimension 3 and equal multiplicity.
# Its centralizer in Sp6(2) has order 7 (the torus GL1(8)).
# Hence any involution commuting with it in H would have to be
# a fixed vector in the kernel. Thus H has no 14, nor 5,13,29.
orbit = {2**i%7 for i in range(3)}
assert len(orbit)==3 and orbit.isdisjoint({-a%7 for a in orbit})
assert gcd(2**6 * (2**6 * (2**6-1)*(2**2-1)), 5*13*29)==1
cert("Ru / 2^6:G2(2), lower bound from 10,14,26,29", Ru,
     [evenB[10],evenB[14],evenB[26],F(2,29)])

# A stronger general exclusion: if H misses 5,13,29 and also 14,
# all 13-singular elements can be counted, not just 26-elements.
# A Sylow of order exactly p gives p-singular mass >=1/p.
cert("Ru / any H missing 10,14 and primes 13,29", Ru,
     [evenB[10],evenB[14],F(1,13),F(2,29)])

# The maximal Ru subgroup (C2^2 x Sz(8)):3 itself has no order
# 15? Do NOT infer that from the direct product: elements in
# the outer coset require a separate check. Instead determine its
# entire spectrum in that coset by the field automorphism.
# An order-3 field automorphism acts irreducibly on C2^2,
# and Shintani norms give 3 times the orders in Sz(2)=5:4.
base = {a*b//gcd(a,b) for a in (1,2) for b in (1,2,4,5,7,13)}
hext = base | {3*b for b in (1,2,4,5)}
print("Ru / (2^2 x Sz(8)):3, stabilizer spectrum", sorted(hext),
      "; 10,14,26 present: preceding certificate does not apply")

# An exact action rather than a subtotal: in J3 there is a single
# involution type. An odd-order element fixes an involution iff its
# centralizer has even order; an even-order element fixes its own.
# 3A and all order-5 elements have even centralizer; 3B,9,17,19
# have odd centralizer. Importantly, order 15 ALSO has odd
# centralizer, because J3 has no element of order 30.
J3 = 50_232_960
cert("J3 / C_J3(2A), exact; zeros 3B and all classes of orders 9,15,17,19",
     J3,[F(1,243),F(1,9),F(2,15),F(2,17),F(2,19)])
print("J3 involution action degree",J3//1920)
```
