```python
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from collections import Counter
from math import gcd, prod

T = F(89, 325)
He = 2**10 * 3**3 * 5**2 * 7**3 * 17
Ru = 2**14 * 3**3 * 5**3 * 7 * 13 * 29
HN = 2**14 * 3**6 * 5**6 * 7 * 11 * 19

def certify(label, size, terms):
    s = sum(terms, F(0))
    d = size*s
    assert d.denominator == 1
    print(label, "disjoint terms", [str(x) for x in terms],
          "delta >=", s, "D >=", d, "gap", 325*d-89*size)
    assert s > T

def isolated(size, p):
    # For self-centralizing Sylow p of order p, Sylow determines
    # a=[N(P):C(P)] uniquely in 1,...,p-1.
    a = (size//p) % p
    assert size%p == 0 and a and (p-1)%a == 0
    return F(p-1, p*a)

# Held: the subgroup Sp4(4) contains SL2(4) x SL2(4) on an
# orthogonal sum of symplectic planes. Take P=C5 in the first
# factor. In B=C_He(P)/P the 5-part of |B| is exactly 5, and
# the second SL2(4) contains a dihedral normalizer of its C5.
# Thus its Sylow-5 automizer has size b>=2. The 5'-fraction in B
# is 1-4/(5b): count by the unique 5-part of a 5-singular element.
# Each 5'-element of B has a unique 5'-lift through central P.
# The mass with 5-part generating a conjugate of P is therefore
# 4/[5a] * (1-4/[5b]), where a | 4 is the automizer in He.
he5 = min(F(4,5*a)*(1-F(4,5*b))
          for a,b in product((1,2,4),(2,4)))
he17 = isolated(He,17)
print("He guaranteed 5-singular mass", he5, "isolated 17 mass", he17)

# ATLAS He maximal subgroup M=(7:3 x L3(2)).2 normalizes the
# first C7, so N_He(C7)=M by maximality and simplicity. To count
# elements of order 21, multiply its 6 generators by each element
# of order 3 in the commuting L3(2). The 7-part recovers C7.
def ord3_in_GL3_2():
    def apply(cols,x):
        return ((cols[0] if x&1 else 0) ^ (cols[1] if x&2 else 0)
                ^ (cols[2] if x&4 else 0))
    mats = [c for c in product(range(1,8), repeat=3)
            if len({apply(c,x) for x in range(8)}) == 8]
    return len(mats), sum(c != (1,2,4) and all(
        apply(c,apply(c,apply(c,x)))==x for x in (1,2,4)) for c in mats)
l3,n3 = ord3_in_GL3_2()
he21 = F(6*n3, 2*21*l3)
print("GL3(2) order and #elements of order 3:", l3, n3)
# For H=2^(1+6).L3(2) every odd cyclic subgroup injects in
# L3(2); in particular H has no 5, 17 or 21.
certify("He / 2^(1+6).L3(2); also any H missing 5,17,21",
        He, [he5,he17,he21])

# ATLAS ambient order data: 29 in Ru and 19 in HN are isolated;
# Ru has no order 91 and HN no orders 77 or 55.
# For p exactly dividing |G|, all p-singular elements together
# have mass (p-1)/(p*[N(P):C(P)]) >= 1/p. This counts mixed
# orders as well as order p itself.
certify("Ru / any H with 7,13,29 not dividing |H|",
        Ru, [F(1,7),F(1,13),isolated(Ru,29)])
certify("HN / any H with 7,11,19 not dividing |H|",
        HN, [F(1,7),F(1,11),isolated(HN,19)])

# Further HN certificate from N_HN(P)=(D10 x U3(5)).2 for its
# distinguished P=C5. A 5'-element of the commuting PSU3(5)
# times a generator of P has 5-part determining P. Hence this
# one family contributes at least the 5'-fraction of PSU3(5)/5
# (meaning: divide the fraction by 5, not a group quotient).
q = 5
def U(m):
    return q**(m*(m-1)//2)*prod(q**i-(-1)**i for i in range(1,m+1))

# In characteristic 5, 5'-elements are precisely semisimple.
# Enumerate determinant-one multisets of norm-one scalars, and
# twisted Frobenius orbit lengths 2+1 and 3. Centralizers are
# taken in GU3; multiply their reciprocal masses by q+1 to
# condition on determinant one. The central 3-quotient preserves
# 5-regularity. An independent count uses the Jordan decomposition
# of the non-semisimple elements (scalar or double eigenvalue).
split = sum((F(q+1,prod(U(v) for v in Counter(x).values()))
             for x in combinations_with_replacement(range(q+1),3)
             if sum(x)%(q+1)==0), F(0))
two = F((q*q-1-(q+1))//2, q*q-1)
three = F((q*q-q+1-gcd(3,q+1))//3, q*q-q+1)
reg = split + two + three
scalar = gcd(3,q+1)
nonreg = (F(scalar*(q**6-1), U(3)//(q+1)) +
          F((q+1-scalar)*(q*q-1), U(2)))
assert reg+nonreg == 1
print("PSU3(5) exact 5'-fraction",reg,"HN distinguished 5-part mass >=",reg/5)
certify("HN / any H missing 5,11,19",
        HN, [reg/5,F(1,11),isolated(HN,19)])
```
