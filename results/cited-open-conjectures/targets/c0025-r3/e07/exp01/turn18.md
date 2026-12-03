```python
from fractions import Fraction as F
from itertools import product

# Check whether the threshold comparison needs any of the 5-local
# analysis or the enumeration of possible 7-fusion systems.
# Inputs from the fixed-vertex graph: a good order-7 subgroup U fixes
# KG(7,2); the centralizer induces A7 or S7 on its seven labels.
p, n, f = 7, 306936, 21
G = 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
H = G // n
assert H % 7 == 0 and H % 49 != 0

# U is Sylow in H, so its normalizer is transitive on Fix(U).
# Its centralizer therefore has 7-part 49. In a Sylow P containing
# U, the central line Z cannot be good, and E=C_P(U)=UZ has order 49.
# Each good direction in P/Z has seven conjugate complements of Z,
# with disjoint fixed sets. All other vertices are in regular P-orbits.
t, = [j for j in range(9) if (n-7*f*j) % 343 == 0]
assert t == 2

# The normalizer of P interchanges these two directions: conjugate
# their good subgroups, then align the centralizer Sylows E, then
# the Sylows P of N_G(E). Its image A on P/Z is therefore monomial.
# In its diagonal subgroup, the first-coordinate projection contains
# the whole U-automizer of order a (the same two Sylow adjustments).
# Its kernel has order >=3: the normalizer of the 7-cycle in A7 on
# Fix(U) multiplies the image of Z by 2, fixing U. Lift to N(E)
# by Sylow conjugacy, then to N(P) by Sylow conjugacy in the kernel
# of the two diagonal actions on E/Z and Z. Swapping the two good
# directions also shows 3|a. In particular |A| >= 2*3*a.
#
# The action on Z is determinant. If e=|N_G(Z):C_G(Z)|, then e<=6;
# the determinant-one image has order b=|A|/e >= a. In C_G(Z)/Z it
# is the Sylow automizer on P/Z. It acts freely on nonzero vectors:
# a determinant-one matrix with eigenvalue 1 is identity or unipotent,
# and the automizer has order prime to 7.
#
# Hence there are 48/b nonidentity 7-classes in C_G(Z)/Z. For each
# representative its centralizer has a self-centralizing-action-free
# Sylow, i.e. the Sylow lies in the center of its normalizer. Burnside's
# normal complement theorem gives 7'-fraction 1/49 in that centralizer.
# Grouping elements by their unique 7-part gives 7'-fraction
# 1-48/(49*b) in the quotient. Every lift with nontrivial 7-part in Z
# is a derangement. Its global sector mass is 6/(7*e)*(1-48/(49*b)).
#
# For U, at least 1/9 of the label image consists of 7'-permutations
# fixing no pair (turn 9), so the disjoint good-U sector gives >=6/(63*a).
known = F(2,29) + F(2,33) + F(2,117)
gap = F(89,325) - known
bounds = {}
for a in (3,6):
    good = F(6,63*a)
    central = F(1,7)*(1-F(48,49*a))
    bounds[a] = good + central
    print("a_U =", a, "good zero mass >=", good, "central zero mass >=", central,
          "sum >=", bounds[a])
seven = min(bounds.values())
assert known == F(5474,37323) and seven > gap
print("7-only comparison:", seven, ">", gap)
print("Fi24'/Fi23 lower bound:", known+seven, "excess:", seven-gap)

# Reproducible fingerprints of the two ordinary rows on P, useful
# independently of any GAP/ATLAS row numbering. For Q=P/Z, group
# its 49 linear characters by the number of zero dual coordinates.
# The other six irreducibles have degree 7 and vanish off Z.
for degree, good, bad in [(57477,14,0), (249458,6,-1)]:
    mult = []
    for dual in ((0,0),(1,0),(1,1)):
        axes = sum(6 if x==0 else -1 for x in dual)
        m = F(degree-bad + 343*bad*(dual==(0,0)) + 7*(good-bad)*axes,343)
        mult.append(m)
    nonlinear = F(degree-bad,49)
    assert all(x.denominator==1 for x in mult+[nonlinear])
    assert sum(m*k for m,k in zip(mult,(1,12,36))) + 6*7*nonlinear == degree
    print("ordinary degree", degree, "multiplicities (trivial, axial, other linear, nonlinear):",
          tuple(map(int,mult+[nonlinear])))
```
