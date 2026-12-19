```python
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import combinations_with_replacement
from math import gcd

# Ly: count the extra mixed-order class using C_Ly(z)=3.McL, |z|=3.
# In McL the non-5-central class has centralizer 25. Its unique order-5
# lift commutes with z; multiplying by z gives an order-15 element with
# centralizer 75 in Ly, since anyone centralizing it centralizes z.
ly = [(15,75), (25,25)] + [(31,31)]*5 + [(33,33)]*2 + [(37,37)]*2 + [(67,67)]*3
d = sum(F(1,c) for _,c in ly)
print("Ly odd-centralizer list by element order:", ly)
print("Ly sum, excess:", d, d-F(89,325))
# Of the 14 odd H-classes in turn 4 at least 13 survive. For 11,15,21
# their H-centralizers have 2-part 2, so the G-centralizer has Sylow 2
# of order 2 and just one involution class: two such H-classes cannot
# fuse. The two 5-classes cannot fuse either (2-parts 2 and 16).
# C_Ly(3A)=3.McL has one involution class, so its H-class cannot fuse
# with another H-class of order 3. Thus at least two 3-classes survive.
assert 27 - (1+2+2+1+1+2+2+2) == len(ly)

# Th: reconstruct the missing 3-power mass by Frobenius divisibility.
# The number of solutions of x^(3^10)=1 is divisible by 3^10. Thus
# the sum of reciprocal centralizers over ALL 3-element classes (with
# identity) has denominator prime to 3. Unlike the same test by element
# order alone, this relates the unknown 9- and 27-centralizers.
q = 3**10
G = 2**15*q*5**3*7**2*13*19*31
def residue(c):
    assert G % c == 0
    return (G//c) % q

# 2.A9 spin module calculation for the deleted A9 permutation module's
# half-spin weights. On an odd torus with reciprocal eigenvalue pairs
# zeta^(+-a_i), the half-spin weights have prescribed sign parity;
# ignoring division by 2 does not affect the fixed dimension.
from itertools import product
def fixed(m, weights):
    return [sum(sum(s*a for s,a in zip(signs,weights))%m==0
                for signs in product([-1,1],repeat=4)
                if signs.count(-1)%2==k) for k in (0,1)]
for m,w in [(3,[1,0,0,0]),(3,[1,1,0,0]),(3,[1,1,1,0]),
            (9,[1,2,3,4]),(15,[3,6,5,0])]:
    print("Th half-spin fixed dimensions:", m,w,fixed(m,w))

# ATLAS 3-local centralizers, using both possibilities for the
# 3-exponent b in the one with a factor 5. Indeed its order is
# 16*5*3^b; its two classes of order 5 have centralizer 30 there,
# giving 1+2*(16*5*3^b)/30 divisible by 5, i.e. b=3 or 7.
# The other centralizers are 3 x G2(3) and 3.[3^8].2A4.
c3a = 3 * 3**6 * (3**6-1) * (3**2-1)
c3central = 8*q
# The two 9-classes in H have H-centralizers 18 and 72 (spin
# fixed dimensions 0,2). They cannot fuse since the former forces
# Sylow 2 of order 2. With one H-class over each G-class, the
# number of commuting involutions is odd, so each 2-part is unchanged.
# No order 9*p or 27*p with p>=5 occurs in Th.
# The two split 15-classes in H are power conjugates with H-centralizer
# 30, so cannot fuse either. All remaining odd-centralizer classes
# other than the known subtotal are one 9-class and three 27-classes.
known = F(38863,160797)
odd = defaultdict(list)
for g in range(2,11):
    for h in combinations_with_replacement(range(3,11),3):
        den = (3**g, *(3**i for i in h))
        odd[sum(map(residue,den))%q].append(den)
solutions = []
for b in (3,7):
    for e,f in product(range(2,11), repeat=2):
        even = (G,c3a,c3central,16*5*3**b,8*3**e,2*3**f)
        for den in odd.get(-sum(map(residue,even))%q, []):
            mass = sum(F(1,c) for c in den)
            assert gcd(sum(F(1,c) for c in even+den).denominator,3)==1
            solutions.append((known+mass,b,e,f,den))
print("Th admissible completions:", len(solutions))
if solutions:
    ds = sorted(set(s[0] for s in solutions))
    print("Th distinct proportions:", len(ds), "min", ds[0], "max", ds[-1])
    print("Th least excess over 89/325:", ds[0]-F(89,325))
    for b in (3,7):
        sol = sorted(x for x in solutions if x[1]==b)
        print("Th b =",b,"solutions",len(sol),"first/last",sol[:3],sol[-3:])
    print("Th distinct 9/27 centralizers:", sorted({s[-1] for s in solutions})[:50])
```
