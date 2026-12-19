```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import gcd

T = F(89, 325)
J4 = 2**21 * 3**3 * 5 * 7 * 11**3 * 23 * 29 * 31 * 37 * 43

# ATLAS J4: E=11_+^(1+2), N=N_G(Z(E))=E:(5 x 2.S4).
# The complement of order 240 acts faithfully on E/Z(E).
# The determinant is its action on Z(E); hence the kernel on
# Z(E) has at least 24 elements. Every nonidentity element of
# this kernel acts without nonzero fixed vectors on E/Z(E):
# in SL2(11) an element fixing a vector is unipotent or identity.
p = 11
fixed = Counter()
for a,b,c,d in product(range(p),repeat=4):
    if (a*d-b*c)%p == 1 and (a-1)*(d-1)%p == (b*c)%p:
        A = (a,b,c,d)
        U = (1,0,0,1)
        for k in range(1,12):
            e,f,g,h = U
            U = ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
            if U == (1,0,0,1):
                fixed[k] += 1
                break
        else:
            raise AssertionError(A)
print("SL2(11) elements fixing a nonzero vector by order:", dict(fixed))
assert set(fixed)=={1,11}

# For each of the >=23 nonidentity elements, take its 121 distinct
# E-conjugates: C_E(u)=Z(E). All are 11'-elements centralizing
# Z(E). Pair them, and the identity, with all 10 generators of
# Z(E). The 11-part determines the line, so the count over its
# conjugates in J4 is disjoint.
N = 11**3*240
m11 = F(10*(1+23*121), N)
big = {23:F(1,23), 29:F(1,29), 31:F(3,31), 37:F(3,37), 43:F(3,43)}
print("J4 distinguished 11-part mass >=",m11)

def cert(label,G,terms):
    s=sum(terms,F(0))
    D=s*G
    assert D.denominator==1 and s>T
    print(label, "delta >=",s,"D >=",D,"325*Dmin-89|G| =",325*D-89*G)

# The worst single allowed isolated prime is 31. This covers
# the 2^10:L5(2) action without any involution-centralizer or
# order-35 input, as well as other 11-free maximal stabilizers.
worst = max(big,key=big.get)
cert("J4, H 11-free and meeting at most one of 23,29,31,37,43; worst="+str(worst),
     J4,[sum(big.values())-big[worst],m11])

# U3(11):2 can contain 37 and 11 but has no 7,23,29,31,43.
h=2*11**3*(11**3+1)*(11**2-1)//gcd(3,12)
assert J4%h==0 and gcd(h,7*23*29*31*43)==1
cert("J4 / U3(11):2, index "+str(J4//h),J4,
     [sum(big.values())-big[37], F(1,7)])

# Ru: test the full automorphism group of L2(25), so the test
# also applies to every intermediate extension of its socle in Ru.
# Inside PGL2(25) all semisimple orders divide 24 or 26; the sole
# other nonidentity order is 5. In particular there is no 10, so
# no order 20 in its extension by the order-two field automorphism.
Ru=2**14*3**3*5**3*7*13*29
base = {n for n in range(1,27) if any(k%n==0 for k in (24,26,5))}
upper = base | {2*n for n in base}
q=25
aut=2*q*(q*q-1)
assert 20 not in upper and gcd(aut,7*29)==1
cert("Ru / H for H <= Aut(L2(25)): orders divisible by 7, or 20, or 29",
     Ru,[F(1,7),F(3,20),F(2,29)])
```
