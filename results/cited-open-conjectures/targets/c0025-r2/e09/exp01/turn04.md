```python
from fractions import Fraction as F
from collections import Counter
from itertools import product

T = F(89,325)
J4 = 2**21*3**3*5*7*11**3*23*29*31*37*43

def certify(label, size, mass):
    d = size*mass
    assert d.denominator == 1
    print(label, "delta >=", mass, "D >=", d,
          "325*Dmin-89*|G| =", 325*d-89*size)
    assert mass > T

# Resolve the 31-containing J4 stabilizer H=2^10:L5(2), which has
# both 5 and 7, so the isolated-primes argument alone did not suffice.
# It lacks 11,23,29,37,43. It also lacks order 35: an odd-order
# cyclic subgroup injects into GL5(2), whereas a semisimple matrix
# of order 35 needs dimension at least 7 (degrees 3+4 or 12).
def ord2(n):
    k, a = 1, 2%n
    while a != 1:
        k, a = k+1, 2*a%n
    return k
print("irreducible degrees for 5,7,35:", [ord2(n) for n in (5,7,35)])
assert min(ord2(35),ord2(5)+ord2(7)) > 5

# J4 contains a subgroup 2^(3+12).(S5 x L3(2)), hence a cyclic
# subgroup A of order 35 (lift the order-35 subgroup through the
# 2-kernel). The Hall {5,7}-part of |J4| is exactly 35. Thus A is
# a central Hall subgroup of C_G(A), and has a normal complement K
# there. For each conjugate of A there are phi(35)*|K| elements
# with {5,7}-part generating A. Their mass is
# phi(35)/(35*[N_G(A):C_G(A)]) >= 1/35.
m35 = F(1,35)

# Second independent source: in C=C_J4(t)=2_+^(1+12).3.M22:2
# take P of order 11. In M22:2 <= M24 the 11-centralizer has order
# 11. The preimage in 3.M22:2 has centralizer of order 33.
# On E/Z(E) (12 dimensions over F2), P acts with nontrivial
# irreducible constituent of degree 10, leaving a nondegenerate
# fixed 2-space. Thus C_E(P) is extraspecial of order 8, D8 or Q8.
# We allow both signs. C_C(P)=P x K with |K|=24 and normal
# Sylow 2-subgroup B=C_E(P). The central involution of B is t.
assert ord2(11)==10

# Count a guaranteed number of y in K whose cyclic subgroup has
# unique involution t. If B=D8, Aut(D8) is a 2-group, so K=D8 x C3;
# each valid element of D8 yields three choices. For Q8, all even
# order elements qualify; outside B at least half have even order
# by pairing y with ty.
def dmul(a,b):
    i,j = divmod(a,2)
    k,l = divmod(b,2)
    return 2*((i+(-1)**j*k)%4)+(j+l)%2
def qmul(a,b):
    i,j = divmod(a,2)
    k,l = divmod(b,2)
    return 2*((i+(-1)**j*k+2*j*l)%4)+(j+l)%2
def good(mul,x):
    v = x
    while v:
        if v==4:  # r^2 in either presentation
            return True
        v = mul(v,x)
    return False
goodD = 3*sum(good(dmul,x) for x in range(8))
goodQ = sum(good(qmul,x) for x in range(8)) + (24-8)//2
print("minimum usable 11'-parts in C_C(P), by sign:", goodD,goodQ)

# Multiply each such y by each generator of P. The 11-part determines
# P and the involution determines t, so summing over conjugates of t
# incurs no overcounting. N_C(P)/C_C(P) has order at most 10.
m11even = F(10*min(goodD,goodQ), 33*8*10)
miso = sum(F(1,p)*k for p,k in [(23,1),(29,1),(37,3),(43,3)])
print("disjoint sources: isolated, divisible by 35, even 11-singular:",
      miso, m35, m11even)
certify("J4 / 2^10:L5(2)", J4, miso+m35+m11even)

# Sharpen J3 exclusions using the reconstructed order masses. In
# particular *any* 5-free H is out, regardless of 17 and 19.
J3=50_232_960
certify("J3, 5-free stabilizer", J3, F(1,15)+F(1,5)+F(2,15))
# For N(3A), the kernel C(3A) is a central extension 3.A6 and has
# no element of order 9: both order-3 types in A6 are real. A lift
# x with x^3=z != 1 would be conjugate to x^-1 z^i, whose cube is
# z^-1, impossible. The normalizer quotient has order at most two.
certify("J3 / N(3A): missing 9,17,19", J3, F(1,9)+F(2,17)+F(2,19))
```

