```python
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial

# Take an order-5 lift u of an M24 frame element of shape 1^4 5^4.
# Its invariant octads each consist of one 5-cycle and three fixed
# positions: each 5-cycle determines its octad by the Steiner property.
# Two different such octads cannot contain the same triple (Golay
# codewords intersect evenly), so each fixed position is omitted once.
# As in turn 9, dim V^u = 8/2. An invariant pair spans two dimensions;
# an invariant octad has four cycles subject to one octad relation.
dim = 4
fixed = 4 + comb(4,2)*2**(dim-2) + 4*2**(dim-3)
assert fixed == 36 and (306936-fixed) % 5 == 0
print("pi(order-5 frame lift) =", fixed)

# Identify the centralizer action on these 36 vertices. Denote the four
# fixed frame vertices by t_i. There are two vertices missing just t_i
# (not commuting with it), denoted x_i and x_i^t_i, and four missing
# precisely t_i,t_j for each pair. The latter four form a regular orbit
# of <t_i,t_j> by the fiber calculation of turn 8.
#
# For i != j, x_i and x_j cannot commute. Otherwise <t_i,x_i> and
# <t_j,x_j> would be commuting S3's. They preserve the ten vertices
# missing no position outside {i,j}, after excluding the other frame
# vertices. They preserve their own triples, hence also the remaining
# four. On those four t_i is a double transposition. Two conjugate
# double transpositions cannot have product of order 3, so t_i*x_i
# would act trivially there. But a vertex y centralizing t_i*x_i must
# commute with t_i: t_i*y inverts t_i*x_i, hence has even order, and
# two outer vertices have product of order at most three.

def mul(p,q):
    return tuple(p[j] for j in q)

identity = tuple(range(4))
double = [p for p in permutations(identity)
          if mul(p,p)==identity and all(i!=j for i,j in enumerate(p))]
assert all(mul(mul(p,q),mul(p,q))==identity for p in double for q in double)

# The eight vertices x_i, x_i^t_i now satisfy the star-transposition
# presentation of S9: any two have product of order 3, and for three
# distinct generators a,b,c, a^b commutes with c. For the latter, if
# a,b are the two at one i, then a^b=t_i. The triple relation is
# symmetric by conjugation. For three distinct indices use this rule:
# if two vertices do not commute, their third vertex misses every
# position in the symmetric difference of their missing positions
# (conjugate by the one commuting with that position). Thus a^b
# misses i,j, and could not fail to commute with c at a third index,
# since no nonframe vertex misses three. This also applies if the
# putative third vertex is a frame vertex: it misses no position.
#
# The star presentation follows from the usual A8 Coxeter presentation
# by taking consecutive transpositions s_1=a_1 and s_j=a_(j-1)^a_j.
# The resulting quotient cannot identify all transpositions, so is S9.
# Its transpositions account for all 36 vertices (the four conjugates
# of x_i^x_j fill the fiber missing i,j). In particular C_G(u) induces
# A9 or S9 on pairs: even products of the outer vertices belong to G,
# and every automorphism of the transposition graph permutes its labels.

def types(n, least=1):
    if n==0:
        yield ()
    for i in range(least,n+1):
        for tail in types(n-i,i):
            yield (i,)+tail

def class_mass(t):
    z = 1
    for j,m in Counter(t).items():
        z *= j**m * factorial(m)
    return F(1,z)

ratios = {}
for group in ("A9","S9"):
    zero = {}
    for t in types(9):
        if group=="A9" and (9-len(t))%2:
            continue
        if any(j%5==0 for j in t):
            continue
        if comb(t.count(1),2)+t.count(2)==0:
            zero[t] = class_mass(t)*(2 if group=="A9" else 1)
    ratios[group] = sum(zero.values())
    print(group, "5'-image types with pi=0 and their masses:", zero,
          "sum:", ratios[group])
    assert all(7 not in t for t in zero)

# Write U=<u>. The kernel on these vertices has 5-part exactly U:
# |G|_5=25, the image has 5-part 5, and U is in the kernel.
# Over each 5'-image, precisely four of every five lifts modulo U
# have 5-part generating U. Counting all conjugates of U has no
# overlap since the 5-part recovers U. For such lifts pi is EXACTLY
# the pair fixed count, as every fixed vertex must already be u-fixed.
# None of these zeros overlap turn 9: any 7-part would be in the kernel
# (the zero image types have no 7), fixing at least 36 vertices rather
# than 21. Orders 29,33,39 are also disjoint from this 5-sector.
masses = {I: {a:F(4,5*a)*r for a in (1,2,4)} for I,r in ratios.items()}
print("mass by centralizer image and |N(U):C(u)|:", masses)
extra = min(m for d in masses.values() for m in d.values())
lower = F(5474,37323) + F(1,63) + extra
print("new disjoint zero mass >=", extra, "delta >=", lower,
      "gap still uncertified =", F(89,325)-lower)
```
