```python
from collections import Counter
from fractions import Fraction as F
from math import factorial, lcm, prod

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for p in partitions(n - k, k):
            yield (k,) + p

# Every even-order Ly class corresponds bijectively to an H=2.A11
# class of elements having the central involution in their cyclic subgroup.
# Count the classes as well as their mass, using the double-cover splitting
# criterion: an A_n class splits upstairs iff its parts are all odd or
# all distinct. Downstairs an S_n class splits iff its parts are distinct odd.
even_classes = Counter()
odd_H_classes = Counter()
even_mass = F(0)
for p in partitions(11):
    if (11 - len(p)) % 2:
        continue
    m = lcm(*p)
    distinct = len(p) == len(set(p))
    odd = m % 2
    n_A = 1 + int(bool(odd and distinct))
    w = F(2, prod(k**e * factorial(e) for k, e in Counter(p).items()))
    if odd:
        odd_H_classes[m] += n_A
        even_classes[2*m] += n_A
        even_mass += w/2
    elif sum(k//2 for k in p if (m//k) % 2) % 4 == 2:
        even_classes[2*m] += n_A * (1 + int(distinct))
        even_mass += w
assert even_mass == F(131, 256)
print("Ly even-order G-class counts:", sorted(even_classes.items()))
print("Ly odd-order H-class counts:", sorted(odd_H_classes.items()))
print("Ly odd-order G-class slots (ATLAS: 53 classes):", 53-even_classes.total())

# Bound fusion of odd H-classes using powering: split 11 and 21 classes
# are inverse pairs in A11, but 7 and 9 do not split there. Print the
# individual H-centralizers, needed to distinguish fusion from new classes.
for p in partitions(11):
    m = lcm(*p)
    if m % 2:
        z = prod(k**e * factorial(e) for k, e in Counter(p).items())
        s = 1 + int(len(p) == len(set(p)))
        print("Ly odd H type", p, "classes", s, "|C_H|", s*z)

# G2(5) contains a Sylow 5 of Ly. Its order-25 elements are the single
# regular unipotent class, with 5-centralizer of order 25. There cannot
# be an even centralizer in Ly (H has no order 25). The only maximal
# overgroups to check for other centralizing primes are the 5-local
# groups: the image of an order-25 element in L3(5) or S6 has order 5,
# and neither image centralizer has a factor 3, 7, or 11.
# For order 33, fixing the eleventh power in the central 3 of 3.McL
# gives two classes, one for each order-11 class of McL.
ly = [(25,25)] + [(31,31)]*5 + [(33,33)]*2 + [(37,37)]*2 + [(67,67)]*3
d = sum(F(1,c) for _,c in ly)
print("Ly certified subtotal:", ly, d, "excess", d-F(89,325))
print("Unaccounted odd-class slots if H has no fusion:",
      53-even_classes.total()-odd_H_classes.total()-len(ly))

# Th: a prospective completion using the ATLAS order multiplicities.
# H/O_2(H)=A9 and odd H-classes are in bijection with odd A9-classes
# by Schur-Zassenhaus. This identifies precisely which element orders
# must be investigated, without assuming all odd elements derange.
th_H = Counter()
for p in partitions(9):
    m = lcm(*p)
    if m % 2:
        th_H[m] += 1 + int(len(p) == len(set(p)))
th_G = {1:1, 3:3, 5:1, 7:1, 9:3, 13:1, 15:2, 19:1,
        21:1, 27:3, 31:2, 39:2}
print("Th odd H-classes:", sorted(th_H.items()))
print("Th minimum odd-centralizer class counts by element order:",
      [(m,n-th_H[m]) for m,n in th_G.items() if n>th_H[m]])
th_partial = F(38863,160797)
print("Th mass still needed:", F(89,325)-th_partial)
```
