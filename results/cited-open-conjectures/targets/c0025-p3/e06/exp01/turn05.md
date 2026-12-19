```python
from fractions import Fraction as F
from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod

# Reconstruct the missing 3-power class masses for Th, without assuming
# that an element of order 27 is self-centralizing.
N = 2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31
M = 3**10
known = F(1,39) + F(1,19) + F(1,21) + F(2,31) + F(2,39)
target = F(89,325)
print("Th: additional mass required", target-known)

# ATLAS order row: three classes each of orders 3, 9 and 27, no
# higher 3-powers, and no order 9p for p>=5 or 54. Consequently
# the centralizers of 27-elements and missed 9-elements are 3-groups.
# H=2^{1+8}.A9 has two classes of odd lifts of 9-cycles. On its
# 8-dimensional spin module the two half-spin weight sets give fixed
# dimensions 0 and 2, respectively.
for parity in (0,1):
    w = [sum((-1)**((j>>i)&1)*(i+1) for i in range(4)) % 9
         for j in range(16) if j.bit_count()%2 == parity]
    print("9-cycle spin weights (twice the exponents)",sorted(w),"fixed",w.count(0))

# Thus the two H-centralizers have orders 18 and 72. They cannot fuse:
# an involution whose centralizer has 2-part 2 lies in a Sylow 2 of
# order 2 (otherwise it and the center of that Sylow centralize a four).
# Every ambient involution centralizing a 9-element comes from one of
# these H-classes. The ambient 2-parts are therefore exactly 2 and 8.

# Frobenius: the number of solutions of x^(3^10)=1 is divisible
# by 3^10. Multiplication of the sum of reciprocal centralizers by
# 3^10 therefore gives zero modulo 3^10 (the remaining factor of N
# is a unit). This is much stronger than the congruence modulo 27.
def residue(c):
    v = F(M,c)
    return (v.numerator * pow(v.denominator,-1,M)) % M

# The non-3 parts of the three order-3 centralizers are 64*7*13
# (the 3 x G2(3) centralizer), 16*5, and 8. Allow the powers of 3
# in the last two to vary, then also report the ATLAS local-order case
# 3^5.(2.A6) and 3^9.(2.A4). Keep those assumptions distinguishable.
unknowns = {}
for e in range(2,11):
    for ks in combinations_with_replacement(range(3,11),3):
        mass = F(1,3**e) + sum(F(1,3**k) for k in ks)
        v = mass*M
        assert v.denominator == 1
        unknowns.setdefault(int(v)%M,[]).append((e,ks,mass))

solutions = []
for i,j in product(range(3,11),range(4,11)):
    if max(i,j) != 10:  # center of a Sylow 3 supplies a 3-class
        continue
    c3 = [3*3**6*(3**6-1)*(3**2-1), 80*3**i, 8*3**j]
    for a,b in product(range(2,11),repeat=2):
        c9hit = [2*3**a,8*3**b]
        r = -sum(residue(c) for c in [N]+c3+c9hit)%M
        for e,ks,mass in unknowns.get(r,[]):
            assert (1+sum(N//c for c in c3+c9hit+[3**e]+[3**k for k in ks]))%M == 0
            solutions.append((i,j,a,b,e,ks,mass))

def summarize(label,ss):
    if not ss:
        print(label,": NO compatible solutions; recheck inputs")
        return
    masses = sorted({s[-1] for s in ss})
    print(label,":",len(ss),"solutions;",len(masses),"distinct missing 3-masses")
    print("delta bounds incl. known classes",known+masses[0],known+masses[-1],
          "minimum minus benchmark",known+masses[0]-target)
    if len(ss)<=30:
        print("rows (v3 of two 3-centralizers, both hit 9-centralizers, missed 9, missed 27s, mass):")
        for s in ss:
            print(*s)
    print("missed-centralizer patterns:",Counter((s[4],s[5]) for s in ss).most_common(20))

summarize("vary both 3-local orders",solutions)
local = [s for s in solutions if s[:2]==(7,10)]
summarize("fixed 3-local orders",local)
# ATLAS power-family input, separated from the class equation:
# the 27 classes form one Galois family, hence have the same size.
gal = [s for s in local if len(set(s[5])) == 1]
summarize("fixed local orders, one 27 power family",gal)

# Specializing a candidate pattern gives every individual class size,
# rather than just a modular witness. Do not select among survivors
# on the basis of which one is closest to the benchmark.
for e,ks in sorted({(s[4],s[5]) for s in gal}):
    cs = [39,19,21,31,31,39,39,3**e]+[3**k for k in ks]
    sizes = [N//c for c in cs]
    d = sum(sizes)
    print("Th pattern",e,ks,"sizes",sizes,"D",d,"delta",F(d,N),"signed",325*d-89*N)

# An unconditional exclusion from the ATLAS prime normalizers for Ly
# needs no 33-class information: include the latter separately to
# show exactly what improvement it provides.
L = 2**8*3**7*5**6*7*11*31*37*67
for cs in ([31]*5+[37]*2+[67]*3,[31]*5+[37]*2+[67]*3+[33]*2):
    d = sum(L//c for c in cs)
    print("Ly subtotal",len(cs),"classes",F(d,L),"D >=",d,"signed >=",325*d-89*L)
```
