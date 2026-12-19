```python
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial, gcd

# Compute pi(u) for the order-7 power u of the 3.21 frame element,
# then determine pi on ALL elements whose 7-part generates <u>.
# On the frame, u has shape 1^3 7^3. Every invariant support fiber
# is affine over Q_B = V/<t_i:i in B> (turn 8). An odd-order affine
# map over F2 has a fixed point, so its fixed fiber has size |Q_B^u|.
# Taking u-invariants is exact; Golay self-duality implies that the
# 6 frame cycles give dim V^u = 6/2 = 3.
v = 306936
dimV = 3
pair_fiber = 2**(dimV-2)      # two fixed positions, no code relation
octad_fiber = 2**(dimV-(2-1)) # two cycles, one invariant octad relation
# An invariant octad consists of one fixed position and one 7-cycle.
# There are at most nine possibilities. The fixed count is v mod 7.
opts = [(j, 3 + comb(3,2)*pair_fiber + j*octad_fiber)
        for j in range(10)]
opts = [(j,f) for j,f in opts if (v-f) % 7 == 0]
assert opts == [(3,21)]
print("invariant octads, pi(u):", opts[0])

# The order-21 frame element cycles the three fixed positions, so
# each occurs in one invariant octad. Count the fixed neighbors of
# a fixed frame vertex. The result holds at every fixed vertex:
# N_G(<u>) is transitive there since <u> is Sylow in Fi23.
k = 2 + 2*pair_fiber + octad_fiber
lam = [n for n in range(k) if (3510-n) % 7 == 0]
mu = [n for n in range(k+1) if (3240-n) % 7 == 0]
assert (k,lam,mu) == (10,[3],[6])
print("fixed commuting graph parameters:", (21,k,lam[0],mu[0]))

# By uniqueness of the triangular graph T(7) from its parameters
# (the exceptional triangular-graph parameter set is T(8)), this
# fixed graph is KG(7,2). Its automorphism group is S7 on pairs.
# Each fixed outer vertex acts on it as an involution fixing exactly
# 11 pairs: itself and its ten neighbors. Only a single transposition
# does this. The 21 induced transpositions are distinct: their fixed
# sets are distinct closed neighborhoods (adjacent vertices have just
# 3 common neighbors). Even products lie in the simple group.
assert [comb(7-2*j,2)+j for j in (1,2,3)] == [11,5,3]

# Thus the image I of C_G(u) on the 21 vertices is A7 or S7. Put
# U=<u>. The fixed point count gives |N_G(U):N_Fi23(U)|=21.
# Since |Fi23|_7=7 and |Aut(U)|=6, |C_G(u)|_7=49. Its kernel K
# on the fixed graph has 7-part of order 7, exactly the central U.
# For a lift of a 7'-permutation of the labels, the 7-part lies in U;
# precisely six of the seven lifts in each U-coset have 7-part
# generating U. Such a lift fixes exactly the pairs its image fixes:
# any fixed vertex must already be fixed by its 7-part.
def cycle_type(p):
    seen = set()
    parts = []
    for i in range(len(p)):
        if i not in seen:
            j, m = i, 0
            while j not in seen:
                seen.add(j)
                m += 1
                j = p[j]
            parts.append(m)
    return tuple(sorted(parts))

from collections import Counter
counts = {"A7": Counter(), "S7": Counter()}
for p in permutations(range(7)):
    t = cycle_type(p)
    fixed_pairs = comb(t.count(1),2) + t.count(2)
    if 7 not in t and fixed_pairs == 0:
        counts["S7"][t] += 1
        if (7-len(t)) % 2 == 0:
            counts["A7"][t] += 1

ratios = {}
for group, order in [("A7", factorial(7)//2), ("S7", factorial(7))]:
    ratios[group] = F(sum(counts[group].values()), order)
    print(group, "7'-types giving pi=0, counts:", dict(counts[group]),
          "fraction of image:", ratios[group])
assert ratios == {"A7": F(1,9), "S7": F(11,36)}

# Sum over all conjugate U without overlap: U is recovered uniquely
# from the element's 7-part. Writing a=[N_G(U):C_G(u)] (a divides 6),
# the exact mass from this family is 6*ratios[I]/(7*a).
# All its orders are divisible by 7, disjoint from the six known
# zero columns of orders 29,33,39. Do not separately add turn 7's
# order-21 count, which can overlap this family.
extra = min(F(6,7*a)*r for a in range(1,7) if 6 % a == 0
            for r in ratios.values())
assert extra == F(1,63)
lower = F(5474,37323) + extra
print("additional certified zero mass >=", extra)
print("delta >=", lower, "still below 89/325 by", F(89,325)-lower)
```
