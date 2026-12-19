```python
from itertools import product
from math import prod
from collections import Counter
import sympy as sp
from sympy.polys.matrices import DomainMatrix

def ci(degrees):
    return tuple(Counter(map(sum, product(*(range(d) for d in degrees))))[i]
                 for i in range(1 + sum(d - 1 for d in degrees)))

print("CI degrees, length, Artinian Hilbert vector, linkage partner degree, partner rank")
for ds, k in [((2,2,3,3),4), ((3,3,3),4), ((3,3),3),
              ((2,3,3,3),4), ((2,2,2,3),2)]:
    v = ci(ds)
    j = len(v) - 2 - k
    print(ds, prod(ds), v, j, sum(v[:j+1]))

# In the height-two branch after Artinian reduction, a base line has
# ideal P=(x,y). At least six of the seven dimensions of P_2 vanish.
# M=P*A has dim M_2 <= 1. If M_2 != 0, choose a in {x,y} with
# R_1*a=M_2. Then M/(a) is concentrated in degree one, of length <=1.
# (a), shifted, is a cyclic quotient of embedding dimension <=1
# killed by a basepoint-free cubic system; hence its length is <=3.
print("height-two length cap:", sum(ci((3,3))) + 1 + sum(ci((3,))))
print("degenerate D length cap:", prod((2,3,3)))
print("small-link (length, maximum deficiency at 2):",
      [(e, e-min(e,3)) for e in range(6)])

# Verify sharpness of the height-two cap on actual nonreduced schemes.
# Homogenizing with an independent variable gives saturated fat points.
B = list(product(range(3), repeat=4))
P2 = [b for b in B if sum(b)==2 and b[0]+b[1]>0]
def divides(a,b):
    return all(i<=j for i,j in zip(a,b))
for omit in P2:
    qs = [q for q in P2 if q!=omit]
    std = [b for b in B if not any(divides(q,b) for q in qs)]
    hf = tuple(sum(sum(b)==i for b in std) for i in range(5))
    print("omitted quadratic exponent, D length, Artinian HF:", omit, len(std), hf)

# Exact rational evaluation for both sides of the proposed 35/36 cutoff.
# Coordinates are [1:x:y:z:w]; the four grid cubics are t_i(t_i-1)(t_i-2)
# on this affine chart, with no common projective point at infinity.
def rank_at(points, k):
    mons = [a for a in product(range(k+1), repeat=4) if sum(a)<=k]
    rows = [[prod(u**v for u,v in zip(p,a)) for a in mons] for p in points]
    return DomainMatrix.from_Matrix(sp.Matrix(rows)).rank()

Y36 = [p for p in B if p[0]<2 and p[1]<2]
for Y in (Y36[:-1], Y36):
    Z = sorted(set(B)-set(Y))
    h2, h4, h3z = rank_at(Y,2), rank_at(Y,4), rank_at(Z,3)
    print("Y length, Y quadrics, h_Y(4), g_Y(4), Z length, Z cubics:",
          len(Y), 15-h2, h4, len(Y)-h4, len(Z), 35-h3z)
    assert 35-h3z == 4+len(Y)-h4

omega = sorted((a for a in product(range(4), repeat=5)
                if sum(a)==3 and 3 not in a[1:4]), reverse=True)
a = omega[9-(4-1)-1]
print("paper omega'_6 and H'_6:", a, sum(a[i]*3**(3-i) for i in range(4)))
```
