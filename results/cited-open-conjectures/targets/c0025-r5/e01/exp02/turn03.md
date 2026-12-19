```python
from fractions import Fraction as F
from math import factorial, lcm, prod
from collections import Counter

def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

# Ly: H=C_Ly(t)=2.A11. Every even-order element of Ly has a unique
# involution in its cyclic subgroup. Count it at that involution.
# In 2.A11 the lift of a product of 2j disjoint transpositions
# squares to t^j. Thus both lifts of an even-order permutation power
# to t iff its half-power has 2 mod 4 transpositions.
odd_H_by_order = Counter()
even_G = F(0)
total = F(0)
for cycles in partitions(11):
    if (11 - len(cycles)) % 2:
        continue
    z = prod(k**e * factorial(e) for k, e in Counter(cycles).items())
    w = F(2, z)
    total += w
    m = lcm(*cycles)
    if m % 2:
        odd_H_by_order[m] += w / 2
        even_G += w / 2
    else:
        swaps = sum(k // 2 for k in cycles if (m // k) % 2)
        assert swaps % 2 == 0
        if swaps % 4 == 2:
            even_G += w
assert total == 1
odd_G = 1 - even_G
assert (256 * odd_G).denominator == 1
print("Ly exact odd-order proportion in G:", odd_G)
print("Ly odd-order proportions in H:", sorted(odd_H_by_order.items()))
# For each nonderanging G-class, its mass is at most the sum of
# the H-masses of its intersections, by counting commuting involutions.
bound = odd_G - sum(odd_H_by_order.values())
print("Ly incidence lower bound:", bound, "minus threshold:", bound-F(89,325))

# Independent partial class sums from the ATLAS local subgroup data.
# A self-centralizing Sylow p of order p with normalizer p:e has
# (p-1)/e classes. For Th, C(13)=3 x 13 and N(13)/C(13) has size
# 12; the entire 13-singular section deranges. In C_Th(3)=3 x G2(3)
# the torus of order 7 contributes an order-21 class with c=21;
# the torus of order 13 contributes two order-39 classes with c=39.
# In C_Ly(3)=3.McL a lift of an 11-element, times the central 3,
# has order 33 and centralizer 33 (its cube has order 11 and its
# eleventh power generates that central 3).
G = {"Ly": 2**8*3**7*5**6*7*11*31*37*67,
     "Th": 2**15*3**10*5**3*7**2*13*19*31}
for name, triples, extra in [
    ("Ly", [(31,31,6),(37,37,18),(67,67,22)], [(33,33)]),
    ("Th", [(13,39,12),(19,19,18),(31,31,15)], [(39,39)]*2+[(21,21)])
]:
    partial = list(extra)
    for p,c,e in triples:
        assert (p-1)%e == 0 and G[name]%(c*e) == 0
        assert (G[name]//(c*e))%p == 1
        partial.extend([(p,c)]*((p-1)//e))
    b = sum(F(1,c) for _,c in partial)
    print(name, "partial (element order, centralizer) list:", sorted(partial))
    print("partial reciprocal sum:", b, "minus threshold:", b-F(89,325))
```
