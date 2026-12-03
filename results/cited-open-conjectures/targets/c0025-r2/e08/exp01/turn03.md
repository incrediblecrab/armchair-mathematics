```python
from fractions import Fraction as F
from collections import Counter
from math import factorial, prod
from shutil import which

print("Other local algebra engines:", {s: which(s) for s in ("magma", "julia", "GAP", "gap4")})
target = F(89,325)

# In Ly, H=2.A11 has just two classes of elements of order 22,
# each with centralizer 22. Their eleventh powers are the central
# involution, so these H-classes are also two distinct G-classes
# with the same centralizers. No other even multiple of 11 occurs.
# For P of order 11, e=[N(P):C(P)] is a multiple of 5 (from A11)
# dividing 10. The entire 11-divisible mass is 10/(11e); e=10
# is impossible since the order-22 classes alone exhaust 1/11.
# Also 3.McL <= Ly supplies a commuting 3, hence 66 divides |C(P)|.
# Among 11-divisible elements only orders 11 and 22 can fix a point.
mass11 = F(10,11*5)
ly11miss = mass11 - 2*F(1,22) - 2*F(1,66)
lylb = ly11miss + F(5,31) + F(2,37) + F(3,67)
print("Ly: 11-divisible missed mass >=", ly11miss, "total >=", lylb,
      "excess >=", lylb-target)

# Th local test: H=C_G(t)=2_+^(1+8).A9 with extraspecial subgroup E.
# delta = average_{h in H}(1-1/fix(h)). Bound fix(h) below using
# commuting involutions inside E alone. Test all three triality actions
# on the singular points of O8+(2), not just the deleted module.
def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n,cap),0,-1):
        for p in partitions(n-k,k):
            yield (k,)+p

V = [v for v in range(512) if v.bit_count()%2 == 0]
sing = {v for v in V if v.bit_count()%4 == 0}
spaces = {frozenset({0})}
for _ in range(4):
    larger = set()
    for W in spaces:
        for v in sing-W:
            coset = {w^v for w in W}
            if coset <= sing:
                larger.add(W|coset)
    spaces = larger
base = next(iter(spaces))
families = [[W for W in spaces if ((len(W&base).bit_length()-1)%2)==i]
            for i in range(2)]
assert len(sing)==136 and [len(f) for f in families]==[135,135]

bounds = [F(0) for _ in range(3)]
weights = F(0)
for p in partitions(9,9):
    if (9-len(p))%2:
        continue
    a, perm = 0, []
    for k in p:
        perm.extend(a+(j+1)%k for j in range(k))
        a += k
    image = {v:sum(1<<perm[j] for j in range(9) if (v>>j)&1) for v in V}
    m = [sum(image[v]==v for v in sing-{0})]
    for fam in families:
        m.append(sum(all(image[v] in W for v in W) for W in fam))
    w = F(2,prod(k**a*factorial(a) for k,a in Counter(p).items()))
    weights += w
    # m fixed nonzero singular vectors in E/Z. Each centralizes a lift
    # h with probability 1/2 over its E-coset; for distinct vectors
    # the signs are pairwise independent by nondegeneracy. If S pass,
    # fix(h)>=1+2S. Cauchy-Schwarz gives E[2S/(1+2S)]>=m/(m+2).
    for i, count in enumerate(m):
        bounds[i] += w*F(count,count+2)
    print("A9 cycle type", p, "mass", w, "fixed singular points", m)
assert weights==1
print("Th: local lower bounds (vector, spin+, spin-):", *bounds)
print("Th: worst triality bound minus target:", min(bounds)-target)
```
