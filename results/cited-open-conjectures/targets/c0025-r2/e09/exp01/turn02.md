```python
from fractions import Fraction as F
from itertools import product
from math import gcd

target = F(89, 325)
G = 50_232_960

# ATLAS J3 inputs: involution centralizer 1920; the two order-3
# centralizers have orders 1080 and 243. There is one class each
# of orders 4 and 8. The element orders are exactly:
orders = {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 17, 19}

def check_mass(label, mass, size):
    D = mass * size
    assert D.denominator == 1
    print(label, "mass =", mass, "count =", D,
          "325*count - 89*|G| =", 325*D - 89*size)

# Frobenius: the number of solutions of x^m=1 is divisible by m
# for m dividing |G|. Every 9-centralizer is a 3-group, since
# orders 18, 45, 153 and 171 are absent. Thus the mass of order 9
# is k/243, and the congruence below determines k uniquely.
a3 = G//1080 + G//243
ks = [k for k in range(244) if (1+a3+k*(G//243)) % 243 == 0]
assert len(ks) == 1
m9 = F(ks[0], 243)

# C(4) lies in C(2), contains a 3 (order 12 exists), and contains
# an 8 (the unique order-4 class contains squares of 8-elements).
# It contains no 5. C(8) is a 2-group.
pairs = [(3*2**a, 2**b) for a,b in product(range(3,8), repeat=2)
         if (1+G//1920+G//(3*2**a)+G//(2**b)) % 128 == 0]
assert len(pairs) == 1
c4,c8 = pairs[0]
print("J3 recovered C(4), C(8), order-9 mass:", c4, c8, m9)

# A 6-centralizer lies in both its involution and its 3-part
# centralizers. Its 3-part cannot have odd centralizer, and
# the absence of order 30 removes the factor 5.
c6_upper = gcd(1920,1080)
while c6_upper % 5 == 0:
    c6_upper //= 5

def isolated_mass(size, p):
    # A self-centralizing Sylow p of order p has normalizer p:a,
    # with a | p-1 and a == size/p mod p by Sylow's theorem.
    assert size % (p*p) != 0 and size % p == 0
    a = (size//p) % p
    assert a and (p-1) % a == 0
    return F(p-1,p*a)

m17,m19 = [isolated_mass(G,p) for p in (17,19)]
for label, mass in [
    ("J3 / L2(16):2, missed orders 8,9,19", 1/F(c8)+m9+m19),
    ("J3 / L2(19), missed orders 4,6,8,17 (lower bound)",
     1/F(c4)+1/F(c6_upper)+1/F(c8)+m17),
    ("J3 / any H missing orders 9,17,19", m9+m17+m19),
    ("J3 / any H missing orders 8,17,19", 1/F(c8)+m17+m19),
    ("J3 / any H with 5,19 not dividing |H|", F(1,5)+m19),
]:
    check_mass(label, mass, G)
    assert mass > target

# ATLAS J4 prime graph: each of the following five primes is isolated.
# Thus the five element counts are exact, and their sets disjoint.
J4 = 2**21*3**3*5*7*11**3*23*29*31*37*43
big = (23,29,31,37,43)
m = {p: isolated_mass(J4,p) for p in big}
print("J4 isolated-prime masses", m)
for allowed in (None, *big):
    s = sum((v for p,v in m.items() if p != allowed), F(0))
    check_mass("J4, H avoids all five except possibly "+str(allowed), s, J4)
    if s < target:
        # Either additional missing prime suffices on its own:
        # 5 and 7 divide |J4| just once, so their singular masses
        # are each >= 1/p, disjoint from all five isolated primes.
        print("  deficit =", target-s,
              "; if 5 absent:", s+F(1,5), "; if 7 absent:", s+F(1,7))
```
