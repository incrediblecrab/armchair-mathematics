```python
from fractions import Fraction as F
from collections import Counter
from itertools import product

T = F(89, 325)
J3 = 50_232_960
He = 2**10 * 3**3 * 5**2 * 7**3 * 17

def score(label, G, terms, exact=False):
    s = sum(terms, F(0))
    D = G*s
    assert D.denominator == 1
    print(label, "exact" if exact else "lower bound",
          "terms", [str(x) for x in terms], "delta", s,
          "D", D, "325D-89|G|", 325*D-89*G)
    assert s > T

# J3, H=S:8 with S a Sylow 3-subgroup of order 3^5.
# H meets all 3-power classes, and its C8 meets the unique
# ambient classes of orders 2,4,8. It also contains an element
# of order 12. Indeed all simple F3[C8]-modules have dimension
# 1 or 2, and the 1-dimensional ones are trivial on C4.
# The C8-invariant elementary abelian factors of S have total
# dimension 5, so at least one 1-dimensional constituent occurs.
# Coprime fixed-point lifting then gives a nontrivial C_S(C4).
orbits = []
unused = set(range(8))
while unused:
    i = min(unused)
    orb = {i, 3*i % 8}
    unused -= orb
    orbits.append(sorted(orb))
print("Frobenius orbits for F3[C8]:", orbits)
assert all(len(o)==2 or 2*o[0]%8==0 for o in orbits)

# All cyclic order-12 subgroups in J3 are conjugate: the order-3
# part must be 3A, and all order-4 elements in C(3A)/<3A>=A6
# are conjugate, with unique order-4 lifts. Thus H meets every
# order-12 class and, by squaring, every order-6 class as well.
# All other orders outside H are exactly 5,10,15,17,19.
score("J3 / 3^(2+1+2):8, index "+str(J3//(243*8)), J3,
      [F(1,15),F(1,5),F(2,15),F(2,17),F(2,19)], exact=True)

# For the specifically embedded Sylow normalizer of 17, the
# Frobenius kernel accounts for 17, and complement C8 accounts
# for all 2-power classes. No other order occurs in 17:8.
hit = [F(1,J3),F(1,1920),F(1,96),F(1,8),F(2,17)]
score("J3 / N(C17), index "+str(J3//136), J3,
      [1-sum(hit)], exact=True)

# Held: obtain a stronger 7-singular certificate without a
# character table, using TWO nonconjugate cyclic 7-subgroups.
# ATLAS local inputs:
# N(P)=(7:3 x L3(2)):2 for its distinguished first C7;
# N(Z(S))=7_+^(1+2):(3 x S3), S extraspecial of order 343,
# with faithful complement action on S/Z(S).
# These lines are nonconjugate: their normalizers have different
# 7-parts (49 versus 343). For each line L count generators
# times selected commuting 7'-elements; the 7-part recovers L.
l3 = 168
l3_7regular = l3 - (l3//21)*6
first = F(6*l3_7regular, 2*21*l3)

# The complement of order 18 acts on Z(S) through F7^*,
# so its kernel has a C3. On the symplectic quotient S/Z(S)
# this C3 acts faithfully with determinant 1, hence without
# fixed vectors. Verify this last step over F7 directly.
def mul(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return ((a*e+b*g)%7,(a*f+b*h)%7,(c*e+d*g)%7,(c*f+d*h)%7)
I = (1,0,0,1)
fixed = Counter()
for a,b,c,d in product(range(7),repeat=4):
    A = (a,b,c,d)
    if (a*d-b*c)%7==1 and A!=I and mul(mul(A,A),A)==I:
        fixed[sum((a*x+b*y-x)%7==0 and (c*x+d*y-y)%7==0
                  for x,y in product(range(7),repeat=2))] += 1
print("SL2(7) order-3 matrices by number of fixed vectors:", dict(fixed))
assert fixed and set(fixed)=={1}

# Its two generators each have 343/7 distinct S-conjugates
# centralizing Z(S), disjoint since they project differently
# to the complement. Together with identity these give 99
# commuting 7'-parts for every conjugate of the central line.
second = F(6*(1+2*(343//7)), 343*18)
print("He disjoint 7-singular contributions:", first, second,
      "total", first+second)
score("He / every H with neither 7 nor 17 dividing |H|", He,
      [first,second,F(2,17)])
```
