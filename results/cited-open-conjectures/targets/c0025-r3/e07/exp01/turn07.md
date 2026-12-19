```python
from fractions import Fraction as F
from math import comb

# Recover pi on an odd-order part of the frame normalizer, without a
# Fi24' table. Structural inputs: the standard Fischer 24-frame has
# normalizer 2^12.M24 in the full group, with frame generators t_i
# satisfying the extended binary Golay code relations. The common
# commuting residue of two frame vertices is the Fi22 graph with
# parameters (3510,693,180,126), excluding the two vertices themselves.
n = 306936
frame = 24
common = [n, 31672, 3512, 3+693, 4+180]

# For a vertex x let B be the frame positions commuting with x.
# An octad product t_O is 1, so |O\B| cannot be 1, 2 or 3:
# one noncommuting generator sends x to a nonneighbor; two send x
# to a distinct neighbor (the A3=S4 calculation from turn 4).
# If three fixed x in product, the first two would send x to the
# same image as the third, impossible. Thus five points of B force
# the whole octad through them into B. If 8<=|B|<24, its contained
# octads make a Steiner 5-(|B|,8,1) design; test divisibility.
possible = [b for b in range(8, 24) if
            all(comb(b-i, 5-i) % comb(8-i, 5-i) == 0 for i in range(5))]
assert possible == [8]
print("possible commuting supports:", [0,1,2,3,4,*possible,24])

# M24 is 5-transitive and transitive on octads. Let u_j be the
# number of vertices having a specified j-set as their EXACT support
# (a specified octad at j=8). Only frame vertices have support 24,
# by maximality of the commuting frame. Invert the incidence counts.
lam = [comb(24-i,5-i)//comb(8-i,5-i) for i in range(5)]
solutions = []
for u8 in range((common[4]-frame)//lam[4]+1):
    u = {8:u8}
    for i in reversed(range(5)):
        u[i] = (common[i] - frame - lam[i]*u8 -
                sum(comb(24-i,j-i)*u[j] for j in range(i+1,5)))
    if min(u.values()) >= 0:
        solutions.append(u)
assert len(solutions) == 1
u = solutions[0]
print("vertices per specified exact support:", dict(sorted(u.items())))
assert (u[0],u[1],u[2],u[3],u[4],u[8]) == (0,0,1024,0,0,32)
print("partition of permutation degree:",
      [24, comb(24,2)*u[2], lam[0]*u[8]])

# The M24 frame permutation of order 21 has shape 3.21. Take an
# odd-order lift: the kernel is a 2-group, so removing the 2-part of
# any lift preserves this shape and gives order 21 inside Fi24'.
# A fixed non-frame vertex would have an invariant pair or octad.
def invariant_sizes(cycles):
    sizes = {0}
    for length in cycles:
        sizes |= {s+length for s in sizes}
    return sorted(sizes)

sizes = invariant_sizes((3,21))
print("order-21 invariant subset sizes:", sizes)
assert not set(sizes).intersection((1,2,8))
print("NEW smooth zero of pi: order-21 lift, pi(g)=0, chi57477(g)+chi249458(g)=-1")

# In fact the support argument applies to the whole inverse image of
# each such M24 element in the SIMPLE frame normalizer (kernel 2^11).
# C_M24(g)=21: the symmetric-group centralizer C3 x C21 has order
# 63, and its intersection with M24 cannot contain the isolated
# 3-cycle (minimum degree 8). Its only possible orders are 21,63.
# Use even just ONE M24 class to give an unconditional-in-this-model
# positive increment, without guessing fusion or a Fi24' centralizer.
G = 2**21*3**16*5**2*7**3*11*13*17*23*29
M24 = 244823040
normalizer = 2**11*M24
increment = F(normalizer, 21*G)
known = F(5474,37323)
print("one class preimage in the simple frame normalizer:",
      normalizer//21, "distinct smooth derangements")
print("new lower bound:", known+increment,
      "gap still uncovered:", F(89,325)-known-increment)
```
