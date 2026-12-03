```python
from fractions import Fraction as F
from math import gcd

T = 2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31
L = 2**8 * 3**7 * 5**6 * 7 * 11 * 31 * 37 * 67
benchmark = F(89, 325)

def subtotal(group, order, rows):
    d = 0
    for label, multiplicity, centralizer in rows:
        s, r = divmod(order, centralizer)
        assert not r and centralizer % 2
        d += multiplicity*s
        print(group, label, "classes", multiplicity, "size EACH", s, "centralizer", centralizer)
    print(group, "certified subtotal", d, "fraction", F(d,order),
          "signed comparison", 325*d-89*order, "gap", F(d,order)-benchmark)

# For |G|_p=p, Sylow's congruence independently checks the ATLAS
# prime normalizers; the number of p-classes is (p-1)/[N:C].
for group, order, normalizers in [
    ("Ly", L, [(31,31,6), (37,37,18), (67,67,22)]),
    ("Th", T, [(13,39,12), (19,19,18), (31,31,15)])]:
    for p,c,e in normalizers:
        print(group, p, "Sylow congruence", (order//(c*e)) % p,
              "p-classes", (p-1)//e)
        assert order % (c*e) == 0 and order//(c*e) % p == 1

# In C_Ly(3A)=3.McL, each of the two self-centralizing 11-classes
# of McL has a unique lift of order 11 per element. Multiplying by
# the fixed 3A yields two ambient 33-classes of centralizer order 33.
# Different C_Ly(3A)-orbits cannot fuse with the 3-part held fixed.
subtotal("Ly", L, [("31",5,31),("33 with 3A part",2,33),
                   ("37",2,37),("67",3,67)])

# In C_Th(x)=3 x G2(3), x of order 3, the regular tori of orders
# 7 and 13 have normalizer index 6 over the torus. This accounts
# for one 21-class and two 39-classes, without a subgroup fusion.
subtotal("Th", T, [("13",1,39),("19",1,19),("21 from G2(3)",1,21),
                   ("31",2,31),("39",2,39)])

# Reconstruct the 7-centralizer as a constraint for the remaining
# Th classes. There is one class of 7s, Sylow 7 has exponent 7,
# and C_H(7) has order 56 in H=2^(1+8).A9: a 7-cycle fixes a
# 2-space on the 8-dimensional orthogonal module. A central
# involution of a Sylow 2-subgroup of C_G(7) sees the same class
# in H, so |C_G(7)|_2=8. Test all possible odd factors, without
# presupposing which of 3,5,13,19,31 can occur.
from sympy import divisors
choices = [8*49*int(k) for k in divisors(T//(2**15*49))
           if (T//(8*49*int(k))+1)%49 == 0 and
           T%(6*8*49*int(k)) == 0]
print("Th possible C(7) by Frobenius alone:", choices)
print("after excluding orders 35,91,133,217:",
      [c for c in choices if gcd(c,5*13*19*31)==1])
```
