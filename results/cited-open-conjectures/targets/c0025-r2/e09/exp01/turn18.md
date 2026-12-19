```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import lcm

G = 50_232_960
# The J3 stabilizer 2^4:(3 x A5) is AGL2(4) on its normal
# translation subgroup: 3 acts by scalars, A5 as SL2(4).
# Enumerate all affine maps to get its spectrum, including 12
# and 10 which subgroup-order divisibility would not settle.
def mul(x,y):
    z = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
    return z ^ (7 if z & 4 else 0)  # t^2+t+1

points = list(product(range(4), repeat=2))
def order(p):
    seen = set()
    n = 1
    for i in range(len(p)):
        if i not in seen:
            j,k = i,0
            while j not in seen:
                seen.add(j)
                j,k = p[j],k+1
            n = lcm(n,k)
    return n

hist = Counter()
for a,b,c,d in product(range(4), repeat=4):
    if mul(a,d) == mul(b,c):
        continue
    for u,v in points:
        p = [4*(mul(a,x)^mul(b,y)^u) + (mul(c,x)^mul(d,y)^v)
             for x,y in points]
        assert len(set(p)) == 16
        hist[order(p)] += 1
assert sum(hist.values()) == 2880
print("AGL2(4) order histogram:", sorted(hist.items()))

# Resolve order 3 without assuming an embedding-specific fusion.
# Each 3B is central in exactly one Sylow 3, its centralizer.
# No 3A is central in a Sylow 3 since 243 does not divide 1080.
nS = G//(243*8)
central3 = (G//243)//nS
assert central3 == 8
# Every order-9 element has a 3B cube: C(3A) has no 9, since
# lifts of order-3 elements of A6 are conjugate to their inverses
# modulo a central 3, which rules out a nontrivial central cube.
# Assign x of order 9 to C_G(x^3), which is a Sylow containing x.
# The fibers have equal size by conjugacy.
assigned9,rem = divmod(G//9,nS)
assert rem == 0
room = 243-assigned9
print("per Sylow: central order-3 elements", central3,
      "assigned order-9 elements", assigned9,
      "places remaining for elements killed by 3 <=",room)
# If an elementary abelian E of order 9 met no 3B, it would
# intersect the central elementary abelian 9 trivially in any
# Sylow containing E; their product would use 81 of those places.
assert 81 > room
# The diagonal torus of GL2(4) is such an E, so H meets 3B.
# Its order 15 guarantees it meets 3A as well. For 5 and 15
# there is a single cyclic-subgroup type per order (Sylow 5 in
# G and in C(3A) respectively); likewise for 6 by Sylow 3 in
# C(2A). Orders 2 and 4 each have one ambient class.
ambient = {1:F(1,G),2:F(1,1920),3:F(49,9720),4:F(1,96),
           5:F(1,15),6:F(1,24),8:F(1,8),9:F(1,9),10:F(1,5),
           12:F(1,12),15:F(2,15),17:F(2,17),19:F(2,19)}
assert sum(ambient.values()) == 1
zeros = sorted(ambient.keys()-hist.keys())
delta = sum(ambient[n] for n in zeros)
D = G*delta
assert D.denominator == 1
print("J3 / AGL2(4), index", G//2880, "complete zero orders", zeros,
      "exact D",D,"delta",delta,"325D-89|G|",325*D-89*G)

# Compare the embedding-specific results computed in the earlier runs.
rows = {"L2(16):2": F(15839,36936), "L2(19)": F(7525,14688),
        "AGL2(4)": delta, "N(<3A>)": F(971,2907),
        "N(Sylow 3)": F(1006,1615), "C(2A)": F(185026,392445),
        "N(Sylow 17)": F(17231,23085)}
for h,s in sorted(rows.items(),key=lambda z:z[1]):
    assert s*G == int(s*G) and s > F(89,325)
    print("J3", h, "D", int(s*G), "delta",s)
print("Any further 5-free stabilizer has delta >= 2/5, above this minimum:",
      F(2,5) > min(rows.values()))
```
